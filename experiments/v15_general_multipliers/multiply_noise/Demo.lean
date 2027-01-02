import Universal
open Multiply.ExactTest
-- All use the same decision function. The Mersenne case has an arithmetic shortcut.
#eval minimum 10 3 1
#eval minimum 10 1 2
#eval minimum 10 4 1
#eval insufficient 2 7 1
#eval insufficient 2 15 1
#eval insufficient 2 31 1
#eval insufficient 2 127 1
-- The next command uses the full graph search and can take over a minute.
#eval minimum 2 3 1
