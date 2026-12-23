import branch.OrbitUnion
import branch.Certify02
import branch.Certify03
import branch.Certify04
import branch.Certify05
import branch.Certify06
import branch.Certify07
import branch.Certify08
import branch.Certify09
import branch.Certify10
import branch.Certify11
import branch.Certify12
import branch.Certify13
import branch.Certify14
import branch.Certify15
import branch.Certify16

/-!
Exact number of support classes up to all permutations preserving the
specified geometry, including interchange of the two outer sides.
The cardinalities refer to supports before exterior columns are chosen.
-/
namespace P723.Branch.Patterns
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000

theorem indexed02 : Indexed (compileMatrix shape02) 244 x02 := by
  rw [geometry02.2.2.2]
  exact indexed_count searched02 <|
    join (P723.Branch.checked ok02_0) <|
      join (P723.Branch.checked ok02_64) <|
      join (P723.Branch.checked ok02_128) <|
      (P723.Branch.checked ok02_192)

theorem count02 : OrbitCount 7 [shape02] 61 :=
  one_pattern certified02 indexed02 chart_ok02 reverse_ok02 (by decide +kernel)

theorem indexed03 : Indexed (compileMatrix shape03) 764 x03 := by
  rw [geometry03.2.2.2]
  exact indexed_count searched03 <|
    join (P723.Branch.checked ok03_0) <|
      join (P723.Branch.checked ok03_64) <|
      join (P723.Branch.checked ok03_128) <|
      join (P723.Branch.checked ok03_192) <|
      join (P723.Branch.checked ok03_256) <|
      join (P723.Branch.checked ok03_320) <|
      join (P723.Branch.checked ok03_384) <|
      join (P723.Branch.checked ok03_448) <|
      join (P723.Branch.checked ok03_512) <|
      join (P723.Branch.checked ok03_576) <|
      join (P723.Branch.checked ok03_640) <|
      (P723.Branch.checked ok03_704)

theorem count03 : OrbitCount 7 [shape03] 382 :=
  one_pattern certified03 indexed03 chart_ok03 reverse_ok03 (by decide +kernel)

theorem indexed04 : Indexed (compileMatrix shape04) 552 x04 := by
  rw [geometry04.2.2.2]
  exact indexed_count searched04 <|
    join (P723.Branch.checked ok04_0) <|
      join (P723.Branch.checked ok04_64) <|
      join (P723.Branch.checked ok04_128) <|
      join (P723.Branch.checked ok04_192) <|
      join (P723.Branch.checked ok04_256) <|
      join (P723.Branch.checked ok04_320) <|
      join (P723.Branch.checked ok04_384) <|
      join (P723.Branch.checked ok04_448) <|
      (P723.Branch.checked ok04_512)

theorem count04 : OrbitCount 7 [shape04] 76 :=
  one_pattern certified04 indexed04 chart_ok04 reverse_ok04 (by decide +kernel)

theorem indexed05 : Indexed (compileMatrix shape05) 1140 x05 := by
  rw [geometry05.2.2.2]
  exact indexed_count searched05 <|
    join (P723.Branch.checked ok05_0) <|
      join (P723.Branch.checked ok05_64) <|
      join (P723.Branch.checked ok05_128) <|
      join (P723.Branch.checked ok05_192) <|
      join (P723.Branch.checked ok05_256) <|
      join (P723.Branch.checked ok05_320) <|
      join (P723.Branch.checked ok05_384) <|
      join (P723.Branch.checked ok05_448) <|
      join (P723.Branch.checked ok05_512) <|
      join (P723.Branch.checked ok05_576) <|
      join (P723.Branch.checked ok05_640) <|
      join (P723.Branch.checked ok05_704) <|
      join (P723.Branch.checked ok05_768) <|
      join (P723.Branch.checked ok05_832) <|
      join (P723.Branch.checked ok05_896) <|
      join (P723.Branch.checked ok05_960) <|
      join (P723.Branch.checked ok05_1024) <|
      (P723.Branch.checked ok05_1088)

theorem count05 : OrbitCount 7 [shape05] 190 :=
  one_pattern certified05 indexed05 chart_ok05 reverse_ok05 (by decide +kernel)

theorem indexed06 : Indexed (compileMatrix shape06) 444 x06 := by
  rw [geometry06.2.2.2]
  exact indexed_count searched06 <|
    join (P723.Branch.checked ok06_0) <|
      join (P723.Branch.checked ok06_64) <|
      join (P723.Branch.checked ok06_128) <|
      join (P723.Branch.checked ok06_192) <|
      join (P723.Branch.checked ok06_256) <|
      join (P723.Branch.checked ok06_320) <|
      (P723.Branch.checked ok06_384)

theorem count06 : OrbitCount 7 [shape06] 111 :=
  one_pattern certified06 indexed06 chart_ok06 reverse_ok06 (by decide +kernel)

theorem indexed07 : Indexed (compileMatrix shape07) 248 x07 := by
  rw [geometry07.2.2.2]
  exact indexed_count searched07 <|
    join (P723.Branch.checked ok07_0) <|
      join (P723.Branch.checked ok07_64) <|
      join (P723.Branch.checked ok07_128) <|
      (P723.Branch.checked ok07_192)

theorem count07 : OrbitCount 8 [shape07] 31 :=
  one_pattern certified07 indexed07 chart_ok07 reverse_ok07 (by decide +kernel)

theorem indexed08 : Indexed (compileMatrix shape08) 354 x08 := by
  rw [geometry08.2.2.2]
  exact indexed_count searched08 <|
    join (P723.Branch.checked ok08_0) <|
      join (P723.Branch.checked ok08_64) <|
      join (P723.Branch.checked ok08_128) <|
      join (P723.Branch.checked ok08_192) <|
      join (P723.Branch.checked ok08_256) <|
      (P723.Branch.checked ok08_320)

theorem count08 : OrbitCount 8 [shape08] 98 :=
  one_pattern certified08 indexed08 chart_ok08 reverse_ok08 (by decide +kernel)

theorem indexed09 : Indexed (compileMatrix shape09) 392 x09 := by
  rw [geometry09.2.2.2]
  exact indexed_count searched09 <|
    join (P723.Branch.checked ok09_0) <|
      join (P723.Branch.checked ok09_64) <|
      join (P723.Branch.checked ok09_128) <|
      join (P723.Branch.checked ok09_192) <|
      join (P723.Branch.checked ok09_256) <|
      join (P723.Branch.checked ok09_320) <|
      (P723.Branch.checked ok09_384)

theorem count09 : OrbitCount 8 [shape09] 98 :=
  one_pattern certified09 indexed09 chart_ok09 reverse_ok09 (by decide +kernel)

theorem indexed10 : Indexed (compileMatrix shape10) 888 x10 := by
  rw [geometry10.2.2.2]
  exact indexed_count searched10 <|
    join (P723.Branch.checked ok10_0) <|
      join (P723.Branch.checked ok10_64) <|
      join (P723.Branch.checked ok10_128) <|
      join (P723.Branch.checked ok10_192) <|
      join (P723.Branch.checked ok10_256) <|
      join (P723.Branch.checked ok10_320) <|
      join (P723.Branch.checked ok10_384) <|
      join (P723.Branch.checked ok10_448) <|
      join (P723.Branch.checked ok10_512) <|
      join (P723.Branch.checked ok10_576) <|
      join (P723.Branch.checked ok10_640) <|
      join (P723.Branch.checked ok10_704) <|
      join (P723.Branch.checked ok10_768) <|
      (P723.Branch.checked ok10_832)

theorem count10 : OrbitCount 8 [shape10] 444 :=
  one_pattern certified10 indexed10 chart_ok10 reverse_ok10 (by decide +kernel)

theorem indexed11 : Indexed (compileMatrix shape11) 582 x11 := by
  rw [geometry11.2.2.2]
  exact indexed_count searched11 <|
    join (P723.Branch.checked ok11_0) <|
      join (P723.Branch.checked ok11_64) <|
      join (P723.Branch.checked ok11_128) <|
      join (P723.Branch.checked ok11_192) <|
      join (P723.Branch.checked ok11_256) <|
      join (P723.Branch.checked ok11_320) <|
      join (P723.Branch.checked ok11_384) <|
      join (P723.Branch.checked ok11_448) <|
      join (P723.Branch.checked ok11_512) <|
      (P723.Branch.checked ok11_576)

theorem count11 : OrbitCount 8 [shape11] 291 :=
  one_pattern certified11 indexed11 chart_ok11 reverse_ok11 (by decide +kernel)

theorem indexed12 : Indexed (compileMatrix shape12) 554 x12 := by
  rw [geometry12.2.2.2]
  exact indexed_count searched12 <|
    join (P723.Branch.checked ok12_0) <|
      join (P723.Branch.checked ok12_64) <|
      join (P723.Branch.checked ok12_128) <|
      join (P723.Branch.checked ok12_192) <|
      join (P723.Branch.checked ok12_256) <|
      join (P723.Branch.checked ok12_320) <|
      join (P723.Branch.checked ok12_384) <|
      join (P723.Branch.checked ok12_448) <|
      (P723.Branch.checked ok12_512)

theorem count12 : OrbitCount 8 [shape12] 146 :=
  one_pattern certified12 indexed12 chart_ok12 reverse_ok12 (by decide +kernel)

theorem indexed13 : Indexed (compileMatrix shape13) 352 x13 := by
  rw [geometry13.2.2.2]
  exact indexed_count searched13 <|
    join (P723.Branch.checked ok13_0) <|
      join (P723.Branch.checked ok13_64) <|
      join (P723.Branch.checked ok13_128) <|
      join (P723.Branch.checked ok13_192) <|
      join (P723.Branch.checked ok13_256) <|
      (P723.Branch.checked ok13_320)

theorem count13 : OrbitCount 8 [shape13] 30 :=
  one_pattern certified13 indexed13 chart_ok13 reverse_ok13 (by decide +kernel)

theorem indexed14 : Indexed (compileMatrix shape14) 372 x14 := by
  rw [geometry14.2.2.2]
  exact indexed_count searched14 <|
    join (P723.Branch.checked ok14_0) <|
      join (P723.Branch.checked ok14_64) <|
      join (P723.Branch.checked ok14_128) <|
      join (P723.Branch.checked ok14_192) <|
      join (P723.Branch.checked ok14_256) <|
      (P723.Branch.checked ok14_320)

theorem count14 : OrbitCount 8 [shape14] 93 :=
  one_pattern certified14 indexed14 chart_ok14 reverse_ok14 (by decide +kernel)

theorem indexed15 : Indexed (compileMatrix shape15) 640 x15 := by
  rw [geometry15.2.2.2]
  exact indexed_count searched15 <|
    join (P723.Branch.checked ok15_0) <|
      join (P723.Branch.checked ok15_64) <|
      join (P723.Branch.checked ok15_128) <|
      join (P723.Branch.checked ok15_192) <|
      join (P723.Branch.checked ok15_256) <|
      join (P723.Branch.checked ok15_320) <|
      join (P723.Branch.checked ok15_384) <|
      join (P723.Branch.checked ok15_448) <|
      join (P723.Branch.checked ok15_512) <|
      (P723.Branch.checked ok15_576)

theorem count15 : OrbitCount 8 [shape15] 320 :=
  one_pattern certified15 indexed15 chart_ok15 reverse_ok15 (by decide +kernel)

theorem indexed16 : Indexed (compileMatrix shape16) 624 x16 := by
  rw [geometry16.2.2.2]
  exact indexed_count searched16 <|
    join (P723.Branch.checked ok16_0) <|
      join (P723.Branch.checked ok16_64) <|
      join (P723.Branch.checked ok16_128) <|
      join (P723.Branch.checked ok16_192) <|
      join (P723.Branch.checked ok16_256) <|
      join (P723.Branch.checked ok16_320) <|
      join (P723.Branch.checked ok16_384) <|
      join (P723.Branch.checked ok16_448) <|
      join (P723.Branch.checked ok16_512) <|
      (P723.Branch.checked ok16_576)

theorem count16 : OrbitCount 8 [shape16] 88 :=
  one_pattern certified16 indexed16 chart_ok16 reverse_ok16 (by decide +kernel)

theorem seven_orbit_count : OrbitCount 7 sevenPatterns 820 :=
  merge_counts count02 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count03 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count04 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count05 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count06 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  none_counted

theorem seven_orbits : CompleteOrbits 7 820 :=
  normalized_orbits seven_orbit_count normalize_seven (by decide +kernel)

theorem eight_orbit_count : OrbitCount 8 eightPatterns 1639 :=
  merge_counts count07 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count08 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count09 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count10 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count11 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count12 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count13 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count14 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count15 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  merge_counts count16 (sub := by decide +kernel) (fresh := by decide +kernel) <|
  none_counted

theorem eight_orbits : CompleteOrbits 8 1639 :=
  normalized_orbits eight_orbit_count normalize_eight (by decide +kernel)

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.seven_orbits
#print axioms P723.Branch.Patterns.eight_orbits
