import Z9Q1
import Z9Q3
namespace Golden.Sep.Z9
open Golden.Cert
set_option maxHeartbeats 8000000
def part714 : WTree := (.split 2 false 524288 part443 part713)
theorem part714_ok : checkW ⟨294912,327680,⟨0,524288,848315,1048576⟩,⟨0,1048576,(-1048576),(-648055)⟩,O,false⟩ ⟨0,0,(-1),0⟩ false part714 = true := (Bool.and_eq_true_iff.mpr ⟨part443_ok,part713_ok⟩)
theorem ok : checkW ⟨294912,327680,⟨0,524288,848315,1048576⟩,⟨0,1048576,(-1048576),(-648055)⟩,O,false⟩ ⟨0,0,(-1),0⟩ false part714 = true := part714_ok
#print axioms ok
