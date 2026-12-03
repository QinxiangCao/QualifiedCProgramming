import Lake
open Lake DSL

package sumlib

require auxlibs from "../auxlibs"
require listlib from "../listlib"

@[default_target]
lean_lib SumLib

@[default_target]
lean_lib SumLibTests
