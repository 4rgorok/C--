module Main where

import System.Environment (getArgs)
import System.IO (readFile, hPutStrLn, stderr)
import System.Directory
import System.Exit
import Control.DeepSeq (deepseq)

import Prelude
import Debug.Trace

import System.Environment ( getArgs )
import System.Exit        ( exitFailure )
import Control.Monad      ( when, foldM )
import Control.Monad.State

import qualified Data.Map as Map
import qualified GHC.Integer (leInteger) 


import Syntax.Abs
import Syntax.Lex   ( Token, mkPosToken )
import Syntax.Par   ( pProgram, myLexer )
import Syntax.Print ( Print, printTree )
import Syntax.Skel  ()

typeMatches :: Value -> Type -> Bool
typeMatches (IntVal _) TypeInt = True
typeMatches (BoolVal _) TypeBool = True
typeMatches (CharVal _) TypeChar = True
typeMatches Undefined _ = True
typeMatches _ _ = False

data Value
    = IntVal Integer
    | BoolVal Bool
    | CharVal Char
    | Undefined
    | NoReturn
    deriving (Show, Eq) 

mapGet :: (Ord k, Show k) => (Map.Map k v) -> k -> IO v
mapGet map arg = case Map.lookup arg map of
    Just value -> return value
    Nothing -> handleError $ "Key not found: " ++ show arg

mapSet :: (Ord k) => (Map.Map k v) -> k -> v -> (Map.Map k v)
mapSet map arg val = Map.insert arg val map

type Loc = Integer
type Var = Ident

type VEnv = Map.Map Ident (Loc, Type)
type Proc = [Value] -> Store -> IO Store
type PEnv = Map.Map Ident Proc
data Store = CStore {currMap :: Map.Map Loc Value, nextLoc :: Loc} deriving Show

newloc:: Store -> (Loc, Store)
newloc (CStore map loc) = (loc, CStore map (loc + 1))

getVar:: VEnv -> Store -> Ident -> IO (Value, Type)
getVar rhoV sto var = do
    (loc, vartype) <- mapGet rhoV var -- check if exists
    value <- mapGet (currMap sto) loc
    return (value, vartype)

setVar:: VEnv -> Store -> Ident -> Value -> IO Store
setVar rhoV sto var val = do
    (loc, vartype) <- mapGet rhoV var
    if typeMatches val vartype
        then do 
            let updatedStore = sto {currMap = mapSet (currMap sto) loc val}
            return updatedStore
        else handleError ("Type mismatch: Variable " ++ show var ++
                     " expects type " ++ show vartype ++
                     ", but got value " ++ show val)

setReturn:: Store -> Value -> IO Store
setReturn sto val = do 
  let loc = -1
  let map = mapSet (currMap sto) loc val 
  let store = CStore map (nextLoc sto)
  return store

getReturn:: Store -> IO Value
getReturn sto = do
    value <- mapGet (currMap sto) (-1)
    return value


handleError:: String -> IO a
handleError message = do
    hPutStrLn stderr ("ERROR: " ++ message)
    exitFailure

evalExpr :: Simple_expression -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store, Value)
evalExpr (EntConst (ConstInt n)) functions variables store = return (functions, variables, store, IntVal n)
evalExpr (EntConst ConstTrue) functions variables store = return (functions, variables, store, BoolVal True)
evalExpr (EntConst ConstFalse) functions variables store = return (functions, variables, store, BoolVal False)
evalExpr (EntConst (ConstChar c)) functions variables store = return (functions, variables, store, CharVal c)
evalExpr (EntVar (VarNormal ident)) functions variables store = do
    (value, _) <- getVar variables store ident
    return (functions, variables, store, value)

evalExpr (ExpAssign (VarNormal ident) Assign expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store
    store'' <- setVar variables' store' ident val
    return (functions', variables', store'', val)

evalExpr (ExpAssign (VarNormal ident) operator expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store
    case val of
        IntVal valInt -> do
            (value, _) <- getVar variables' store' ident
            case (operator, value) of
                (PlusEq, IntVal value_origin) -> do
                    store'' <- setVar variables' store' ident (IntVal(value_origin + valInt))
                    return (functions', variables', store'', IntVal(value_origin + valInt))
                (MinusEq, IntVal value_origin) -> do
                    store'' <- setVar variables' store' ident (IntVal(value_origin - valInt))
                    return (functions', variables', store'', IntVal(value_origin - valInt))
                (MulEq, IntVal value_origin) -> do
                    store'' <- setVar variables' store' ident (IntVal(value_origin * valInt))
                    return (functions', variables', store'', IntVal(value_origin * valInt))
                (DivEq, IntVal value_origin) -> do
                    if valInt == 0 then do handleError "division by 0"
                    else do
                        store'' <- setVar variables' store' ident (IntVal(div value_origin valInt))
                        return (functions', variables', store'', IntVal(div value_origin valInt))
                (ModEq, IntVal value_origin) -> do
                    if valInt == 0 then do handleError "division by 0"
                    else do
                        store'' <- setVar variables' store' ident (IntVal(mod value_origin valInt))
                        return (functions', variables', store'', IntVal(mod value_origin valInt))
                (_, _) -> handleError "Variable must be an integer"
        _ -> handleError "Variable must be an integer"

-- bolean
evalExpr (NotExpr expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store
    case val of
        BoolVal valbool -> return (functions', variables', store', BoolVal(not valbool))
        _ -> handleError "Not expression must be done on a boolean"

evalExpr (OrExp expr1 expr2) functions variables store = do
    (functions', variables', store', v1) <- evalExpr expr1 functions variables store
    (functions'', variables'', store'', v2) <- evalExpr expr2 functions' variables' store'
    case (v1, v2) of
        (BoolVal val1, BoolVal val2) -> 
            return (functions'', variables'', store'', BoolVal (val1 || val2))  -- Proceed if both are integers
        _ -> handleError "Type mismatch: boolean or must be done on booleans"

evalExpr (AndExpr expr1 expr2) functions variables store = do
    (functions', variables', store', v1) <- evalExpr expr1 functions variables store
    (functions'', variables'', store'', v2) <- evalExpr expr2 functions' variables' store'
    case (v1, v2) of
        (BoolVal val1, BoolVal val2) -> 
            return (functions'', variables'', store'', BoolVal (val1 && val2))  -- Proceed if both are integers
        _ -> handleError "Type mismatch: boolean or must be done on booleans"


evalExpr (RelExpr expr1 op expr2) functions variables store = do
    (functions', variables', store', v1) <- evalExpr expr1 functions variables store
    (functions'', variables'', store'', v2) <- evalExpr expr2 functions' variables' store'
    case (v1, v2) of
        (IntVal val1, IntVal val2) -> 
            return (functions'', variables'', store'', BoolVal (applyRelOp op val1 val2))  -- Proceed if both are integers
        _ -> handleError "Type mismatch: Both operands must be integers for relational operation"

evalExpr (MulExpr expr1 op expr2) functions variables store = do
    (functions', variables', store', v1) <- evalExpr expr1 functions variables store
    (functions'', variables'', store'', v2) <- evalExpr expr2 functions' variables' store'
    case (v1, v2) of
        (IntVal val1, IntVal val2) -> 
           case op of
                Div -> if val2 == 0 then handleError "Division by 0" else return (functions'', variables'', store'', IntVal (applyMulOp op val1 val2))
                Mod -> if val2 == 0 then handleError "Division by 0" else return (functions'', variables'', store'', IntVal (applyMulOp op val1 val2))
                Mul -> return (functions'', variables'', store'', IntVal (applyMulOp op val1 val2))
        _ -> handleError "Type mismatch: Multiplication or division must be done on integers"

evalExpr (SumExpr expr1 op expr2) functions variables store = do
    (functions', variables', store', v1) <- evalExpr expr1 functions variables store
    (functions'', variables'', store'', v2) <- evalExpr expr2 functions' variables' store'
    case (v1, v2) of
        (IntVal val1, IntVal val2) -> 
            return (functions'', variables'', store'', IntVal (applyAddOp op val1 val2))
        _ -> handleError "Type mismatch: Addition or subtraction must be done on integers"

evalExpr (NegOp expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store
    case val of
        IntVal val1 -> 
            return (functions', variables', store', IntVal (-1 * val1))
        _ -> handleError "Type mismatch: negation must be done on integers"


evalExpr (EntCall (FunCall ident args)) functions variables store = do
    prc <- mapGet functions ident
    (argValues, functions', variables', store') <- evalArgs args functions variables store
    storeRet <- setReturn store' NoReturn
    nstore <- prc (reverse argValues) store'
    returnValue <- getReturn nstore
    endstore <- setReturn nstore NoReturn
    return (functions, variables, endstore, returnValue)

evalArgs :: Arguments -> PEnv -> VEnv -> Store -> IO ([Value], PEnv, VEnv, Store)
evalArgs ArgsEmpty functions variables store = return ([], functions, variables, store)
evalArgs (Args argList) functions variables store = extractArgs argList functions variables store
  where
    extractArgs :: Argument_list -> PEnv -> VEnv -> Store -> IO ([Value], PEnv, VEnv, Store)
    extractArgs (ArgListSingle expr) functions variables store = do
        (functions', variables', store', val) <- evalExpr expr functions variables store
        return ([val], functions', variables', store')
    extractArgs (ArgList argList expr) functions variables store = do
        (rest, functions', variables', store') <- extractArgs argList functions variables store
        (functions'', variables'', store'', val) <- evalExpr expr functions' variables' store'
        return (rest ++ [val], functions'', variables'', store'')

applyRelOp :: Relational_operator -> Integer -> Integer -> Bool
applyRelOp Equal = (==)
applyRelOp NotEqual = (/=)
applyRelOp Greater = (>)
applyRelOp GreaterEq = (>=)
applyRelOp Less = (<)
applyRelOp LessEq = (<=)

applyMulOp :: Mul_operator -> Integer -> Integer -> Integer
applyMulOp Div = div
applyMulOp Mul = (*)
applyMulOp Mod = mod

applyAddOp :: Sum_operator -> Integer -> Integer -> Integer
applyAddOp Sub = (-)
applyAddOp Add = (+)

execStmt :: Statement -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execStmt (StatementDecl (Decl variableType (VarNoInit ident))) functions variables store = do
    let (location, store') = newloc store
    let variables' = mapSet variables ident (location, variableType)
    store'' <- setVar variables' store' ident Undefined
    return (functions, variables', store'')

execStmt (StatementLocalFun (FuncDecl funType ident params body)) functions variables store = do
    let paramNames = extractParams params
    let paramTypes = extractTypes params
    let prc args st = do let (variables', st') = foldl (\(var, sto) (name, vtype) -> let (loc, sto') = newloc sto in (mapSet var name (loc, vtype), sto')) (variables, st) (zip paramNames paramTypes)
                            in let functions' = mapSet functions ident prc 
                            in do
                                if (length args /= length paramNames) then do handleError "wrong number of input parameters"
                                    else do
                                    st'' <- foldM (\crstate (val, name) -> setVar variables' crstate name val) st' (zip args paramNames) 
                                    (xd, xd2, finalstore) <- execStmtBody body functions' variables' st''
                                    ret <- getReturn finalstore
                                    if typeMatches ret funType then do 
                                        return finalstore
                                    else do handleError "Function returned wrong type"

    return (mapSet functions ident prc, variables, store)

execStmt (StatementExp expr) functions variables store = do
    (functions', variables', store', _) <- evalExpr expr functions variables store
    return (functions', variables', store')

execStmt (StatementIf (If cond thenBody)) functions variables store =  do
    (functions', variables', store', condVal) <- evalExpr cond functions variables store 
    case condVal of
        BoolVal valbool -> if valbool
                            then execStmtBody thenBody functions' variables' store'
                            else return (functions', variables', store')
        _ -> handleError "condition isnt boolean"

execStmt (StatementIf (IfElse cond thenBody elseBody)) functions variables store = do
    (functions', variables', store', condVal) <- evalExpr cond functions variables store 
    case condVal of
            BoolVal valbool -> if valbool
                                then execStmtBody thenBody functions' variables' store'
                                else execStmtBody elseBody functions' variables' store'
            _ -> handleError "condition isnt boolean"

execStmt (StatementWhile (While cond thenBody)) functions variables store =  do
    (functions', variables', store', condVal) <- evalExpr cond functions variables store 
    case condVal of
            BoolVal valbool -> if valbool then do 
                                (functions'', variables'', store'') <- execStmtBody thenBody functions' variables' store'
                                execStmt (StatementWhile (While cond thenBody)) functions'' variables'' store''
                                else return (functions', variables', store')
            _ -> handleError "condition isnt boolean"

execStmt (StatementFor (For var beg end body)) functions variables store =  do
    store' <- setVar variables store var (IntVal beg)
    (functions'', variables'', store'') <- execForLoop (StatementFor (For var beg end body)) functions variables store'
    return (functions'', variables'', store'')
    
execStmt (StatementPrint expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store 
    case val of
        IntVal valint -> liftIO $ print valint
        CharVal valchar -> liftIO $ print valchar
        BoolVal valbool -> liftIO $ print valbool
        _ -> do handleError "Unknown data type"
    return (functions', variables', store')

execStmt (StatementReturn expr) functions variables store = do
    (functions', variables', store', val) <- evalExpr expr functions variables store
    newloc <- setReturn store' val
    return (functions', variables', newloc)

execForLoop :: Statement -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execForLoop (StatementFor (For var beg end body)) functions variables store =  do
    (currVar, vartype) <- getVar variables store var
    case currVar of
        IntVal currInt -> do
            if currInt <= end then do
                (functions', variables', store') <- execStmtBody body functions variables store
                store'' <- setVar variables' store' var (IntVal(currInt + 1))
                execForLoop (StatementFor (For var beg end body)) functions' variables' store''
            else return (functions, variables, store)
        _ -> handleError "variable is not an int"


execStmtBody :: Statement_body -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execStmtBody (StatementBody stmtList) functions variables store = do
    --liftIO $ print variables
    store `seq` do
        (functions', variables', store') <- execStmtList stmtList functions variables store
        return (functions, variables, store')

execStmtList :: Statement_list -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execStmtList StatementListEmpty functions variables store = return (functions, variables, store)
execStmtList (StatementList stmt stmtList) functions variables store = do
    (functions', variables', store') <- execStmt stmt functions variables store
    store' `seq` do
        retVal <- getReturn store'
        case retVal of
            NoReturn -> execStmtList stmtList functions' variables' store'  
            _ -> do return (functions', variables', store')

execDecls :: Declaration_list -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execDecls (Decl1 declList decl) functions variables store = do
    (functions', variables', store') <- execDecls declList functions variables store
    (functions'', variables'', store'') <- execDecl decl functions' variables' store'
    return (functions'', variables'', store'')
execDecls (Decl2 decl) functions variables store = execDecl decl functions variables store

execDecl :: Declaration -> PEnv -> VEnv -> Store -> IO (PEnv, VEnv, Store)
execDecl (VarDecl varDecl) functions variables store = execStmt (StatementDecl varDecl) functions variables store
execDecl (FunDecl (FuncDecl funType ident params body)) functions variables store = do
    let paramNames = extractParams params
    let paramTypes = extractTypes params
    let prc args st = do let (variables', st') = foldl (\(var, sto) (name, vtype) -> let (loc, sto') = newloc sto in (mapSet var name (loc, vtype), sto')) (variables, st) (zip paramNames paramTypes)
                            in let functions' = mapSet functions ident prc 
                            in do
                                if (length args /= length paramNames) then do handleError "wrong number of input parameters"
                                else do 
                                    st'' <- foldM (\crstate (val, name) -> setVar variables' crstate name val) st' (zip args paramNames) 
                                    (xd, xd2, finalstore) <- execStmtBody body functions' variables' st''
                                    ret <- getReturn finalstore
                                    if typeMatches ret funType then do 
                                        return finalstore
                                    else do handleError "Function returned wrong type"

    return (mapSet functions ident prc, variables, store)

extractParams :: Function_parameters -> [Ident]
extractParams ParamsEmpty = []
extractParams (Params paramList) = extractParamList paramList

extractParamList :: Parameter_list -> [Ident]
extractParamList (ParamsSingle (ParamNormal _ ident)) = [ident]
extractParamList (ParamsList paramList (ParamNormal _ ident)) = ident : extractParamList paramList

extractTypes :: Function_parameters -> [Type]
extractTypes ParamsEmpty = []
extractTypes (Params paramList) = extractTypesList paramList

extractTypesList :: Parameter_list -> [Type]
extractTypesList (ParamsSingle (ParamNormal vtype _)) = [vtype]
extractTypesList (ParamsList paramList (ParamNormal vtype _)) = vtype : extractTypesList paramList

execMain :: Main_function -> PEnv -> VEnv -> Store -> IO ()
execMain (Main body) functions variables store = do
    execStmtBody body functions variables store
    return ()

execProgram :: Program -> PEnv -> VEnv -> Store -> IO ()
execProgram (Progr decls mainFunc) functions variables store = do
    (functions', variables', store') <- execDecls decls functions variables store 
    execMain mainFunc functions' variables' store'
    return ()

execProgram (Progr2 mainFunc) functions variables store = do 
    execMain mainFunc functions variables store
    return ()

runInterpreter :: Program -> IO ()
runInterpreter program = do
    store <- setReturn sto0 NoReturn
    execProgram program rhoP0 rhoV0 store

main :: IO ()
main = do
    args <- getArgs
    -- Check if a file path is provided
    case args of
        [filePath] -> do
            fileExist <- doesFileExist filePath
            if not fileExist
            then do
                handleError "file does not exist"
            else do
                content <- readFile filePath
                compute content
        _ -> handleError "Usage: ./interpreter <file-path>"

rhoP0:: PEnv
rhoP0 = Map.fromList []

rhoV0:: VEnv
rhoV0 = Map.fromList []

sto0:: Store
sto0 = CStore (Map.fromList []) 0

compute s =
    case pProgram (myLexer s) of
        Left err -> do
            --putStrLn "\nParse              Failed...\n"
            putStrLn err
            exitFailure
        Right e -> do
            --putStrLn "Parse Successful!"
            runInterpreter e


