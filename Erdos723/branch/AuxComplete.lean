import branch.AuxCases0
import branch.AuxCases1
import branch.AuxCases2
import branch.AuxCases3
import branch.AuxCases4
import branch.AuxCases5
import branch.AuxCases6
import branch.AuxCases7
namespace P723.Branch.Auxiliary
set_option maxHeartbeats 800000000
set_option maxRecDepth 60000

def recorded : List Case :=
  List.append (entries000.map Prod.fst) <|
  List.append (entries001.map Prod.fst) <|
  List.append (entries002.map Prod.fst) <|
  List.append (entries003.map Prod.fst) <|
  List.append (entries004.map Prod.fst) <|
  List.append (entries005.map Prod.fst) <|
  List.append (entries006.map Prod.fst) <|
  List.append (entries007.map Prod.fst) <|
  List.append (entries008.map Prod.fst) <|
  List.append (entries009.map Prod.fst) <|
  List.append (entries010.map Prod.fst) <|
  List.append (entries011.map Prod.fst) <|
  List.append (entries012.map Prod.fst) <|
  List.append (entries013.map Prod.fst) <|
  List.append (entries014.map Prod.fst) <|
  List.append (entries015.map Prod.fst) <|
  List.append (entries016.map Prod.fst) <|
  List.append (entries017.map Prod.fst) <|
  List.append (entries018.map Prod.fst) <|
  List.append (entries019.map Prod.fst) <|
  List.append (entries020.map Prod.fst) <|
  List.append (entries021.map Prod.fst) <|
  List.append (entries022.map Prod.fst) <|
  List.append (entries023.map Prod.fst) <|
  List.append (entries024.map Prod.fst) <|
  List.append (entries025.map Prod.fst) <|
  List.append (entries026.map Prod.fst) <|
  List.append (entries027.map Prod.fst) <|
  List.append (entries028.map Prod.fst) <|
  List.append (entries029.map Prod.fst) <|
  List.append (entries030.map Prod.fst) <|
  List.append (entries031.map Prod.fst) <|
  List.append (entries032.map Prod.fst) <|
  List.append (entries033.map Prod.fst) <|
  List.append (entries034.map Prod.fst) <|
  List.append (entries035.map Prod.fst) <|
  List.append (entries036.map Prod.fst) <|
  List.append (entries037.map Prod.fst) <|
  List.append (entries038.map Prod.fst) <|
  List.append (entries039.map Prod.fst) <|
  List.append (entries040.map Prod.fst) <|
  List.append (entries041.map Prod.fst) <|
  List.append (entries042.map Prod.fst) <|
  List.append (entries043.map Prod.fst) <|
  List.append (entries044.map Prod.fst) <|
  List.append (entries045.map Prod.fst) <|
  List.append (entries046.map Prod.fst) <|
  List.append (entries047.map Prod.fst) <|
  List.append (entries048.map Prod.fst) <|
  List.append (entries049.map Prod.fst) <|
  List.append (entries050.map Prod.fst) <|
  List.append (entries051.map Prod.fst) <|
  List.append (entries052.map Prod.fst) <|
  List.append (entries053.map Prod.fst) <|
  List.append (entries054.map Prod.fst) <|
  List.append (entries055.map Prod.fst) <|
  List.append (entries056.map Prod.fst) <|
  List.append (entries057.map Prod.fst) <|
  List.append (entries058.map Prod.fst) <|
  List.append (entries059.map Prod.fst) <|
  List.append (entries060.map Prod.fst) <|
  List.append (entries061.map Prod.fst) <|
  List.append (entries062.map Prod.fst) <|
  List.append (entries063.map Prod.fst) <|
  List.append (entries064.map Prod.fst) <|
  List.append (entries065.map Prod.fst) <|
  List.append (entries066.map Prod.fst) <|
  List.append (entries067.map Prod.fst) <|
  List.append (entries068.map Prod.fst) <|
  List.append (entries069.map Prod.fst) <|
  List.append (entries070.map Prod.fst) <|
  List.append (entries071.map Prod.fst) <|
  List.append (entries072.map Prod.fst) <|
  List.append (entries073.map Prod.fst) <|
  List.append (entries074.map Prod.fst) <|
  List.append (entries075.map Prod.fst) <|
  List.append (entries076.map Prod.fst) <|
  List.append (entries077.map Prod.fst) <|
  List.append (entries078.map Prod.fst) <|
  List.append (entries079.map Prod.fst) <|
  List.append (entries080.map Prod.fst) <|
  List.append (entries081.map Prod.fst) <|
  List.append (entries082.map Prod.fst) <|
  List.append (entries083.map Prod.fst) <|
  List.append (entries084.map Prod.fst) <|
  List.append (entries085.map Prod.fst) <|
  List.append (entries086.map Prod.fst) <|
  entries087.map Prod.fst

theorem recorded_bound : CheckedList recorded :=
  append check000 <|
  append check001 <|
  append check002 <|
  append check003 <|
  append check004 <|
  append check005 <|
  append check006 <|
  append check007 <|
  append check008 <|
  append check009 <|
  append check010 <|
  append check011 <|
  append check012 <|
  append check013 <|
  append check014 <|
  append check015 <|
  append check016 <|
  append check017 <|
  append check018 <|
  append check019 <|
  append check020 <|
  append check021 <|
  append check022 <|
  append check023 <|
  append check024 <|
  append check025 <|
  append check026 <|
  append check027 <|
  append check028 <|
  append check029 <|
  append check030 <|
  append check031 <|
  append check032 <|
  append check033 <|
  append check034 <|
  append check035 <|
  append check036 <|
  append check037 <|
  append check038 <|
  append check039 <|
  append check040 <|
  append check041 <|
  append check042 <|
  append check043 <|
  append check044 <|
  append check045 <|
  append check046 <|
  append check047 <|
  append check048 <|
  append check049 <|
  append check050 <|
  append check051 <|
  append check052 <|
  append check053 <|
  append check054 <|
  append check055 <|
  append check056 <|
  append check057 <|
  append check058 <|
  append check059 <|
  append check060 <|
  append check061 <|
  append check062 <|
  append check063 <|
  append check064 <|
  append check065 <|
  append check066 <|
  append check067 <|
  append check068 <|
  append check069 <|
  append check070 <|
  append check071 <|
  append check072 <|
  append check073 <|
  append check074 <|
  append check075 <|
  append check076 <|
  append check077 <|
  append check078 <|
  append check079 <|
  append check080 <|
  append check081 <|
  append check082 <|
  append check083 <|
  append check084 <|
  append check085 <|
  append check086 <|
  check087

theorem recorded_count : recorded.length = 352 := by decide +kernel
end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.recorded_count
#print axioms P723.Branch.Auxiliary.recorded_bound
