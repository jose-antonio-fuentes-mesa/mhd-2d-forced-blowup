/-
Section 2 of the paper: Proposition 2.3 (one step). The proof is the content of Sections 3-9, and it is
finished in `Mhd.Final.Assembly`.
-/
import Mhd.Final.Assembly

namespace MHD

/-- **Proposition 2.3 (one step).** -/
theorem one_step (k : ℕ) (hk : 2 ≤ k) : OneStep k := oneStep_of_config (by omega)

end MHD
