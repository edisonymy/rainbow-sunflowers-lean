import Rainbow.Main
import OAI.Combinatorics.Sunflower.PlanarInput
import Lean.Util.CollectAxioms

/-! The hypothesis of `Rainbow.Main` is OpenAI's theorem, so it can be discharged. -/

namespace Rainbow.Unconditional

theorem planarPrice : PlanarPrice :=
  fun x => OAI.Combinatorics.Sunflower.exists_planar_point x

theorem rainbow : RainbowBound := Rainbow.rainbow planarPrice
theorem conjecture51 : Conjecture51 := Rainbow.conjecture51 planarPrice
theorem conjecture52 : Conjecture52 := Rainbow.conjecture52 planarPrice

end Rainbow.Unconditional

#print axioms Rainbow.Unconditional.rainbow
#print axioms Rainbow.Unconditional.conjecture51
#print axioms Rainbow.Unconditional.conjecture52

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Rainbow.Unconditional.rainbow, ``Rainbow.Unconditional.conjecture51,
      ``Rainbow.Unconditional.conjecture52] do
    for ax in ← Lean.collectAxioms thm do
      unless allowed.contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
