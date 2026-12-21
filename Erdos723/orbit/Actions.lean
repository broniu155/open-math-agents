import Common

/-!
Relabellings of the canonical Pasch. The four low bits of k are,
in order, the flips of the two loose pairs, the interchange of their
groups, and the exchange of the two sides. The other two groups are
interchanged exactly when the two flip bits differ. Each table entry
has five bits. Orbit.lean checks the table against the incidence data.
-/
namespace P723

def move (k : Fin 16) (p : Fin 19) : Fin 19 :=
  ⟨((0x8CA0F7352A5B0E82982219011939B07A54C594C740443202327360F5256C298E808864046507B9AA4B167414C110C808CA0F7356C4A8E82986408811939B07AD8A494C740C81102327360F62D2A298E819022046507B9AC5A927414C3204409460F7352A5B1073144120C128B9B07A54C598A838824182517360F5256C315071048304A307B9AA4B168398A2090609460F7356C4A90731483104128B9B07AD8A498A839062082517360F62D2A3150720C4104A307B9AC5A928398A418820 >>> ((k.val*19+p.val)*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

end P723
