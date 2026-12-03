import Lake
open Lake DSL

package graphlib

require auxlibs from "../auxlibs"
require setsclass from "../sets"
require listlib from "../listlib"
require maxminlib from "../maxminlib"

@[default_target]
lean_lib GraphLib

@[default_target]
lean_lib GraphLibTests
