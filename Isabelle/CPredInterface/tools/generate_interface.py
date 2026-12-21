"""Generate instance organization from the existing operation parameter tuple."""
from pathlib import Path
import argparse,json,re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check',action='store_true',help='compare generated interfaces without writing')
parser.add_argument('--output-directory',type=Path,help='generate a separate review copy')
args=parser.parse_args()

def publish(path,text):
    if args.output_directory: path=args.output_directory/path.relative_to(LIB)
    if args.check:
        if path.read_text(encoding='utf-8')!=text: raise SystemExit('generated interface differs: '+str(path))
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text,encoding='utf-8',newline='\n')

LIB=Path(__file__).resolve().parents[1]
ISA=LIB.parent
source=(ISA/'SeparationLogic/ArrayLib.thy').read_text(encoding='utf-8')
header=source.split('locale ArrayLibSig_Operations_Internal = ',1)[1].split('\n\nlocale ArrayLibSig',1)[0]
params=re.findall(r'(?:\bfor|\band)\s+(\w+)\s*::',header.split('\n  for ',1)[1].join(['for ', '']))
assert len(params)==14,params
tuple_=' '.join(params)
core=tuple_
decl='  for '+header.split('\n  for ',1)[1].rstrip()
out=['theory IsabellePrinterPrelude\n  imports Printer_Integer Printer_Indexed_Values "SimpleC_SL.SimpleCSeparationLogic"\n    "SimpleC_PredModule.RecordCellLaws" "SimpleC_PredModule.RecordElementByteBridge"\n    "SimpleC_PredModule.RecordArrayInitializedByteBridge"\nbegin\nML_file "Printer_External_Syntax.ML"\nnamed_theorems qcp_strategy_proofs "Independently proved strategy correctness conditions"\ninterpretation source_memory: FunAssertion.SL by unfold_locales',
     'locale QCP_Operations_Internal = ArrayLibSig_Operations_Internal '+tuple_+'\n'+decl+'\nbegin']
out += [
    'abbreviation (input) qcp_sac_sepcon where "qcp_sac_sepcon \\<equiv> sepcon"',
    'abbreviation (input) qcp_sac_wand where "qcp_sac_wand \\<equiv> wand"',
    'abbreviation (input) qcp_sac_emp where "qcp_sac_emp \\<equiv> emp"']
tags=['Bool','Char','UChar','Short','UShort','Int','UInt','Int64','UInt64','Int128','UInt128','Ptr']
scalar_cells={tag:(str(width),store) for tag,width,store in [
    ('Bool',1,'bool'),('Char',1,'char'),('UChar',1,'uchar'),
    ('Short',2,'short'),('UShort',2,'ushort'),('Int',4,'int'),('UInt',4,'uint'),
    ('Int64',8,'int64'),('UInt64',8,'uint64'),('Int128',16,'int128'),('UInt128',16,'uint128'),
    ('Float',4,'float'),('Double',8,'double'),('LongDouble',16,'long_double')]}
scalar_cells['Ptr']=('ptr_size_Z','ptr')
def cell_arguments(tag):
    size,store=scalar_cells[tag]
    return size+' store_'+store+' undef_store_'+store
for tag in tags:
    out+=['sublocale '+tag+'Cell: Store'+tag+'AsElement_Internal '+tuple_+' by unfold_locales']
for tag in tags:
    actual=core+' '+cell_arguments(tag)
    for suffix,locale in [('', 'ArrayLib_Operations_Internal'),('2','Array2Lib_Operations_Internal'),('3','Array3Lib_Operations_Internal')]:
        out+=['sublocale '+tag+'Array'+suffix+': '+locale+' '+actual+' by unfold_locales']
for tag in tags:
    out+=['sublocale '+tag+'PtrArray2: PtrArray2Lib_Operations_Internal '+tuple_+' '+cell_arguments(tag)+' by unfold_locales']
for tag in ['Float','Double','LongDouble']:
    out+=['sublocale '+tag+'Cell: Store'+tag+'AsElement_Internal '+tuple_+' by unfold_locales']
    actual=core+' '+cell_arguments(tag)
    for suffix,locale in [('', 'ArrayLib_Operations_Internal'),('2','Array2Lib_Operations_Internal'),('3','Array3Lib_Operations_Internal')]:
        out+=['sublocale '+tag+'Array'+suffix+': '+locale+' '+actual+' by unfold_locales']
out+=['sublocale strings?: StringLib_Operations_Internal '+tuple_+'\n  by unfold_locales']
out+=['end',
      r'''parse_translation \<open>
  let
    fun store name ctxt [p, v] = Syntax.read_term ctxt name $ p $ v
      | store _ _ ts = raise TERM ("Printer typed-store arity", ts);
    fun undef name ctxt [p] = Syntax.read_term ctxt name $ p
      | undef _ _ ts = raise TERM ("Printer undefined-store arity", ts);
  in
    [("_printer_store_int", store "store_int"),
     ("_printer_undef_int", undef "undef_store_int"),
     ("_printer_store_ptr", store "store_ptr"),
     ("_printer_undef_ptr", undef "undef_store_ptr")]
  end
\<close>

bundle qcp_c_notation
begin
unbundle simplec_c_notation
end

bundle qcp_integer_notation
begin
unbundle bit_operations_syntax
notation zquot (infixl "\<div>" 70)
notation zrem (infixl "%" 70)
end

bundle qcp_typed_store
begin
syntax
  "_printer_store_int" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
    ("_ # INT |-> _" [76, 76] 75)
  "_printer_undef_int" :: "logic \<Rightarrow> logic"
    ("_ # INT |->'_" [76] 75)
  "_printer_store_ptr" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
    ("_ # PTR |-> _" [76, 76] 75)
  "_printer_undef_ptr" :: "logic \<Rightarrow> logic"
    ("_ # PTR |->'_" [76] 75)
end''',
      r'''bundle qcp_sac
begin
declaration \<open>fn _ => Context.mapping I (fn ctxt =>
    let
      fun op_term name = Proof_Context.read_const {proper = false, strict = false} ctxt name;
      fun pure_op name =
        let val canonical = op_term ("Interface.DerivedNamesSig." ^ name)
          fun expanded term = Envir.beta_eta_contract (Proof_Context.expand_abbrevs ctxt term)
        in case try op_term name of
          SOME term => if Term.aconv_untyped (expanded term, expanded canonical)
            then term else canonical
        | _ => canonical
        end;
      fun spatial_group names = (case try (map op_term) names of
          SOME terms => if map (length o binder_types o fastype_of) terms = [2, 2, 0]
            then SOME terms else NONE
        | NONE => NONE);
      val direct_spatial = spatial_group ["sepcon", "wand", "emp"];
      val selected_spatial = spatial_group ["qcp_sac_sepcon", "qcp_sac_wand", "qcp_sac_emp"];
      val spatial = (case direct_spatial of SOME terms => SOME terms | NONE => selected_spatial);
      val pure_specs =
        [("coq_prop", Mixfix (Input.string "PURE _", [100], 100, Position.no_range)),
         ("exp", Binder (Input.string "EX ", 10, 10, Position.no_range)),
         ("allp", Binder (Input.string "ALL ", 10, 10, Position.no_range))];
      fun spatial_patterns_of [sep, wand, emp] =
            [(sep, Infixl (Input.string "**", 75, Position.no_range)),
             (wand, Infixr (Input.string "-*", 60, Position.no_range)),
             (emp, Mixfix (Input.string "emp", [], 1000, Position.no_range))]
        | spatial_patterns_of _ = [];
      val spatial_patterns = maps spatial_patterns_of (the_list spatial);
      val extra_specs =
        [("derivable1", Infix (Input.string "|--", 40, Position.no_range)),
         ("logic_equiv", Infix (Input.string "--||--", 39, Position.no_range)),
         ("andp", Infixl (Input.string "&&", 65, Position.no_range)),
         ("orp", Infixl (Input.string "||", 60, Position.no_range)),
         ("truep", Mixfix (Input.string "TT", [], 1000, Position.no_range)),
         ("coq_prop",
           Mixfix (Input.string "\<lceil>_\<rceil>\<^sub>p", [0], 1000, Position.no_range))];
      fun existing_infix name mixfix =
        let
          val expected = (case mixfix of
              Infix (text, pri, _) => SOME (Printer.No_Assoc, fst (Input.source_content text), pri)
            | Infixl (text, pri, _) => SOME (Printer.Left_Assoc, fst (Input.source_content text), pri)
            | Infixr (text, pri, _) => SOME (Printer.Right_Assoc, fst (Input.source_content text), pri)
            | _ => NONE);
          fun matches (Const (constant, _)) =
                (case (expected, Printer.get_infix (Syntax.prtabs (Proof_Context.syntax_of ctxt))
                    (Lexicon.mark_const constant)) of
                  (SOME (_, d, _), SOME {delim, ...}) => d = delim
                | _ => false)
            | matches _ = false;
        in matches (pure_op name) orelse matches (op_term ("Interface.DerivedNamesSig." ^ name)) end;
      val specs = pure_specs @ extra_specs
        |> filter_out (fn (name, mixfix) => existing_infix name mixfix);
      val patterns = spatial_patterns @ map (fn (name, mixfix) => (pure_op name, mixfix)) specs;
      val removals = patterns @ maps spatial_patterns_of (the_list direct_spatial @ the_list selected_spatial) @ map (fn (name, mixfix) =>
        (op_term ("Interface.DerivedNamesSig." ^ name), mixfix)) specs;
    in ctxt |> Proof_Context.notation false Syntax.mode_default removals
      |> Proof_Context.notation true Syntax.mode_default patterns
    end)\<close>
end''',
      'locale QCP_Rules_Internal = Array3LibSig_Internal '+tuple_+' + PtrArray2LibSig_Internal '+tuple_+' + QCP_Operations_Internal '+tuple_+'\n'+decl]
profiles={}
strings=['theory Printer_String_Instances\n  imports IsabellePrinterPrelude\nbegin',
    r'''text \<open>Literal-pool operations retain the source contract, including its collapse
  for invalid literals. No concrete literal pool or address layout is selected.\<close>''']
for bits in [32,64]:
    for endian in ['BigEndian','LittleEndian']:
        name='QCP'+str(bits)+('BE' if endian=='BigEndian' else 'LE')
        actual=' '.join(['CArch.Arch'+str(bits)+'.'+p for p in ['ptr_size','ptr_align','addr_max_unsigned']]+[
          'FunAssertion.SL.'+p for p in ['join','is_unit','mstore','mstore_noninit']]+[
          'CArch.'+endian+'.'+p for p in ['bytes_eqm','n_bytes_to_Z','Z_to_n_bytes','merge_n_bytes','merge_short','merge_int','merge_int64']])
        # Endian byte equality is the eighth operation; the common tuple contains 14 fixed operations.
        assert len(actual.split())==14
        for kind in ['Operations','Rules']:
            out+=['locale '+name+'_'+kind+'_Internal = QCP_'+kind+'_Internal '+actual]
        out+=['locale '+name+'_Operations = '+name+'_Operations_Internal',
              'locale '+name+'_Rules = '+name+'_Operations\nbegin\n'
              'sublocale rules?: '+name+'_Rules_Internal\n  by unfold_locales\nend']
        profiles[name]=dict(bits=bits,endian='big' if endian=='BigEndian' else 'little',
                            operations=name+'_Operations',laws=name+'_Rules',model='FunAssertion.SL.model',
                            literal_pool_module='SimpleCSeparationLogic.naive_C_Rules'+str(bits))
        pool=profiles[name]['literal_pool_module']
        strings+=['locale '+name+'_String_Operations = '+name+'_Operations\nbegin\n'
            'abbreviation GlobalStrings where "GlobalStrings \\<equiv> '+pool+'.GlobalStrings"\n'
            'abbreviation GlobalStrings_missing where "GlobalStrings_missing \\<equiv> '+pool+'.GlobalStrings_missing"\nend',
            'locale '+name+'_String_Rules = '+name+'_Rules + '+name+'_String_Operations\nbegin\n'
            'sublocale strings?: StringLibSig_Internal '+actual+' '+pool+'.GlobalStrings '+pool+'.GlobalStrings_missing\n'
            '  using '+pool+'.literal_pool_contract\n'
            '  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)\nend']
out+=['end']
strings+=['end']
publish(LIB/'IsabellePrinterPrelude.thy','\n\n'.join(out)+'\n')
publish(LIB/'Printer_String_Instances.thy','\n\n'.join(strings)+'\n\n')
publish(LIB/'config/PROFILES.json',json.dumps(dict(interface_version=3,profiles=profiles),indent=2)+'\n')

if __name__=='__main__':print('Four profiles generated from the existing operation tuple')
