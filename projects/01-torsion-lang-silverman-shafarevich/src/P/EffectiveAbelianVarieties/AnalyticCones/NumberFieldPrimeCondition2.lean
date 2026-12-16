import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting

def NumberFieldPrimeCondition_31 : Prop :=
  ∀ (k : snocLast) [NumberField k] (p : ℕ) [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (z : AlgebraicNumbers),
    (∀ g : DualCondition k, SubalgebraMatrixCondition e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end AlgebraicNumberSetting
