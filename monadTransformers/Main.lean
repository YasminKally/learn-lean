-- doug
structure Config where
  useASCII : Bool := false
  currentPrefix : String := ""
  showHidden : Bool := false

structure Count where
  files : Nat := 0
  dirs : Nat := 0

def usage : String :=
  "Usage: doug [--ascii]
Options:
\t-a\tShow files and directories whose names begin with a dot
\t--ascii\tUse ASCII characters to display the directory structure"

structure CliOptions where
  config : Config := {}
  rootDir : Option System.FilePath := none

def parseArgs (opts : CliOptions) : List String → Option CliOptions
  | [] => some opts
  | "--ascii" :: rest =>
    parseArgs { opts with config := { opts.config with useASCII := true } } rest
  | "-a" :: rest =>
    parseArgs { opts with config := { opts.config with showHidden := true } } rest
  | arg :: rest =>
    if arg.startsWith "-" then
      none
    else
      match opts.rootDir with
      | none => parseArgs { opts with rootDir := some ⟨arg⟩ } rest
      | some _ => none

def configFromArgs (args : List String) : Option CliOptions :=
  parseArgs {} args

def Config.preFile (cfg : Config) : String :=
  if cfg.useASCII then "|--" else "├──"

def Config.preDir (cfg : Config) : String :=
  if cfg.useASCII then "|  " else "│  "

def Config.fileName (cfg : Config) (file : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {file}"

def Config.dirName (cfg : Config) (dir : String) : String :=
  s!"{cfg.currentPrefix}{cfg.preFile} {dir}/"

def Config.inDirectory (cfg : Config) : Config :=
  { cfg with currentPrefix := cfg.preDir ++ " " ++ cfg.currentPrefix }

abbrev ConfigIO (α : Type) : Type := StateT Count (ReaderT Config IO) α

inductive Entry where
  | file : String → Entry
  | dir : String → Entry

def toEntry (path : System.FilePath) : ConfigIO (Option Entry) := do
  let cfg ← read
  match path.components.getLast? with
  | none => pure (some (.dir ""))
  | some "." | some ".." => pure none
  | some name =>
    if name.startsWith "." && !cfg.showHidden then
      pure none
    else
      pure (some (if (← path.isDir) then .dir name else .file name))

def dirLT (e1 : IO.FS.DirEntry) (e2 : IO.FS.DirEntry) : Bool :=
  e1.fileName < e2.fileName

def doList [Applicative f] : List α → (α → f Unit) → f Unit
  | [], _ => pure ()
  | x :: xs, action =>
    action x *>
    doList xs action

def showFileName (file : String) : ConfigIO Unit := do
  modify fun c => { c with files := c.files + 1 }
  IO.println s!"{(← read).currentPrefix} {file}"

def showDirName (dir : String) : ConfigIO Unit := do
  modify fun c => { c with dirs := c.dirs + 1 }
  IO.println s!"{(← read).currentPrefix} {dir}/"

partial def dirTree (path : System.FilePath) : ConfigIO Unit := do
  match ← toEntry path with
    | none => pure ()
    | some (.file name) => showFileName name
    | some (.dir name) =>
      showDirName name
      let contents ← path.readDir
      withReader (·.inDirectory)
        for d in contents.qsort dirLT do
          dirTree d.path

def main (args : List String) : IO UInt32 := do
  match configFromArgs args with
  | some opts =>
    let root := opts.rootDir.getD (← IO.currentDir)
    if !(← root.pathExists) then
      IO.println s!"Directory does not exist: {root}"
      pure 1
    else if !(← root.isDir) then
      IO.println s!"{root} is not a directory"
      pure 1
    else
      let (_, counts) ← ((dirTree root).run {}).run opts.config
      IO.println s!"Viewed {counts.files} files in {counts.dirs} directories."
      pure 0
  | none =>
    IO.eprintln s!"Didn't understand argument(s) {" ".intercalate args}\n"
    IO.eprintln usage
    pure 1
