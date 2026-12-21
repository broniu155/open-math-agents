import Common

/-!
Bridge from normalized support triples to the 168-bit covering problem.
The coordinate tables are auxiliary data only. Their finite specifications
are checked below before they are used in the proof.
-/
namespace P723
open Finset

/- Each entry in a coordinate table takes five bits. -/
private def coord (table i : ℕ) : Fin 19 :=
  ⟨((table >>> (i*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

def ta (j : Fin 168) : Fin 19 := coord 0x739CE6B5AD6318C5AD6B5294A4A5294210842108420E739CE739CE7318C6318C6318C6318A5294A5294A5294A521084210842108421084210842106318C6318C6318C6318C6318C6310842108421084210842108421084210821084210842108421084210842108421 j.val
def tb (j : Fin 168) : Fin 19 := coord 0x841EF841EF841CE841CE841CE841CE7358C5AD4A4A5CD6316B5292983D8C5AD4A4A4E739E0F6316B529294210883DCE735AD529494A4E739CA52960F739CD6B54A5252942108318C683DCE735AD6318B5ACE739CA52946318E0F739CD6B58C62D6B42108318C621084 j.val
def tc (j : Fin 168) : Fin 19 := coord 0x9465194651946519465194651946518C62E8BA2E8BA5293A4E93A4E8C6308C2308C18B52652942509425062D498C6307C60F8C1D1839CD5260F52652941F283E5074A0E7354983D498C6307C60F8C1D1839CD62E0F62E0F73652941F283E5074A0E7358B83D8B83DCD j.val
/-- The triple represented by a bit position. -/
def candidate (j : Fin 168) : Finset (Fin 19) := {ta j, tb j, tc j}

/-- Adjoin the five fixed triples to the chosen candidate triples. -/
def decode (x : ℕ) : Finset (Finset (Fin 19)) :=
  insert central pasch ∪ (univ.filter fun i : Fin 168 => x.testBit i.val).image candidate

end P723
