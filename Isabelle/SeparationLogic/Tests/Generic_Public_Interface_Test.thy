theory Generic_Public_Interface_Test
  imports "SimpleC_SL.SimpleCSeparationLogic" "SimpleC_SL.SL_GraphLib"
begin

ML \<open>
  val _ = List.app (fn (actual, expected) => if actual = expected then ()
    else error "A public element carrier changed its expanded type")
    [(@{typ StoreBoolAsElement.A}, @{typ int}),
     (@{typ StoreCharAsElement.A}, @{typ int}),
     (@{typ StoreUCharAsElement.A}, @{typ int}),
     (@{typ StoreShortAsElement.A}, @{typ int}),
     (@{typ StoreUShortAsElement.A}, @{typ int}),
     (@{typ StoreIntAsElement.A}, @{typ int}),
     (@{typ StoreUIntAsElement.A}, @{typ int}),
     (@{typ StoreInt64AsElement.A}, @{typ int}),
     (@{typ StoreUInt64AsElement.A}, @{typ int}),
     (@{typ StoreInt128AsElement.A}, @{typ int}),
     (@{typ StoreUInt128AsElement.A}, @{typ int}),
     (@{typ StorePtrAsElement.A}, @{typ int}),
     (@{typ StoreFloatAsElement.A}, @{typ fp32}),
     (@{typ StoreDoubleAsElement.A}, @{typ fp64}),
     (@{typ StoreLongDoubleAsElement.A}, @{typ fp128}),
     (@{typ StoreFiniteFloatAsElement.A}, @{typ fp32}),
     (@{typ StoreFiniteDoubleAsElement.A}, @{typ fp64}),
     (@{typ StoreFiniteLongDoubleAsElement.A}, @{typ fp128})];
  fun check name expected =
    let val actual = map (fn ((n,T),_) => (n,T)) (Locale.params_of @{theory} name)
    in if actual = expected then ()
      else error ("Public interface has changed parameters or types: " ^ name) end;
  val _ = check @{locale ArrayLibCoreSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale Element_Store_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale ArrayLib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale ELEMENT_STORE}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale ArrayLib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale ArrayLibSig_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale ArrayLibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreBoolAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreCharAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreUCharAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreShortAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreUShortAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreIntAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreUIntAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreInt64AsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreUInt64AsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreInt128AsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreUInt128AsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StorePtrAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreFloatAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreDoubleAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreLongDoubleAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreFiniteFloatAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreFiniteDoubleAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StoreFiniteLongDoubleAsElement}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale Array2LibCoreSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale Array2Lib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale Array2Lib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale Array2LibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale Array3LibCoreSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale Array3Lib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale Array3Lib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale Array3LibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale PtrArray2LibCoreSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale PtrArray2Lib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale PtrArray2Lib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale PtrArray2LibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale MapLib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale MapLibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StringLib_Operations}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StringLib_Properties}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale StringLibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("GlobalStrings", @{typ "(string \<Rightarrow> addr) \<Rightarrow> 'm Model_L"}),
     ("GlobalStrings_missing", @{typ "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale GraphLibCoreSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale MatrixLayoutStore}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale MatrixRowsRepLib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale MatrixPtrRowsRepLib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("sizeA", @{typ "int"}),
     ("storeA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"}),
     ("undefstoreA", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"})];
  val _ = check @{locale GraphLibSig}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check @{locale BooleanIntMatrixGraphModelLib}
    [("arch_ptr_size", @{typ "nat"}),
     ("arch_ptr_align", @{typ "int"}),
     ("arch_addr_max_unsigned", @{typ "int"}),
     ("join", @{typ "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"}),
     ("is_unit", @{typ "'m \<Rightarrow> bool"}),
     ("mstore", @{typ "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"}),
     ("mstore_noninit", @{typ "addr \<Rightarrow> 'm Model_L"}),
     ("endian_n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("endian_Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("vertex_count", @{typ "'g \<Rightarrow> int"}),
     ("graph_wf", @{typ "'g \<Rightarrow> bool"}),
     ("vertex_valid", @{typ "'g \<Rightarrow> int \<Rightarrow> bool"}),
     ("graph_step", @{typ "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"})];
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
      else error "An independent string operation acquired a law premise")
    @{thms StringLibSig.AsciiToZ_def StringLibSig.ZToAscii_def
      StringLibSig.StringLength_def StringLibSig.StringToList_def};
  val _ = List.app (fn th => if null (Thm_Deps.all_oracles [th]) then ()
      else error "Canonical endian equivalence depends on an oracle")
    @{thms canonical_endian_iff};
\<close>


context
  fixes arch_ptr_size :: "nat"
    and arch_ptr_align :: "int"
    and arch_addr_max_unsigned :: "int"
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: "int"
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

lemma ELEMENT_STORE_implementation_iff:
  "ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA \<longleftrightarrow> ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA"
proof
  assume current: "ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA"
  interpret C: ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA by (rule current)
  show "ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA" by unfold_locales
next
  assume legacy: "ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA"
  interpret L: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA by (rule legacy)
  have endian: "CEndianSig_Internal byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
      (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)
      (CEndian_Operations.merge_short endian_n_bytes_to_Z)
      (CEndian_Operations.merge_int endian_n_bytes_to_Z)
      (CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" by unfold_locales
  have source: "CEndianSig endian_n_bytes_to_Z endian_Z_to_n_bytes"
    using endian canonical_endian_iff by blast
  interpret E: CEndianSig endian_n_bytes_to_Z endian_Z_to_n_bytes by (rule source)
  show "ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA"
    by unfold_locales (fact L.store_to_undefstore L.storeA_shift L.undefstoreA_shift L.store_to_align L.undefstore_to_align)+
qed

end

context
  fixes arch_ptr_size :: "nat"
    and arch_ptr_align :: "int"
    and arch_addr_max_unsigned :: "int"
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> 'm Model_L"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> 'm Model_L"
begin

lemma StringLibSig_implementation_iff:
  "StringLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes GlobalStrings GlobalStrings_missing \<longleftrightarrow> StringLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv GlobalStrings GlobalStrings_missing"
proof
  assume current: "StringLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes GlobalStrings GlobalStrings_missing"
  interpret C: StringLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes GlobalStrings GlobalStrings_missing by (rule current)
  show "StringLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv GlobalStrings GlobalStrings_missing" by unfold_locales
next
  assume legacy: "StringLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z) (CEndian_Operations.merge_short endian_n_bytes_to_Z) (CEndian_Operations.merge_int endian_n_bytes_to_Z) (CEndian_Operations.merge_int64 endian_n_bytes_to_Z) CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv GlobalStrings GlobalStrings_missing"
  interpret L: StringLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv GlobalStrings GlobalStrings_missing by (rule legacy)
  have endian: "CEndianSig_Internal byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
      (CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)
      (CEndian_Operations.merge_short endian_n_bytes_to_Z)
      (CEndian_Operations.merge_int endian_n_bytes_to_Z)
      (CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" by unfold_locales
  have source: "CEndianSig endian_n_bytes_to_Z endian_Z_to_n_bytes"
    using endian canonical_endian_iff by blast
  interpret E: CEndianSig endian_n_bytes_to_Z endian_Z_to_n_bytes by (rule source)
  show "StringLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes GlobalStrings GlobalStrings_missing"
    by unfold_locales (fact L.GlobalStrings_split L.GlobalStrings_merge L.GlobalStrings_missing_split L.GlobalStrings_missing_merge L.GlobalStrings_split_existing)+
qed

end

end
