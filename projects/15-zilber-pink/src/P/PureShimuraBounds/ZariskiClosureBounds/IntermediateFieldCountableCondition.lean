import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.OrthoMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEquivSubCondition
open PureShimura PureShimura.BinaryPolynomialImpl

def ValuationSubringCondition_4 (P : ∀ {n : ℕ} (_ : LieLattice n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : LieLattice n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), ContainsSpecialLinearImpl R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def FrameConditionCondition (F : ℕ → ℕ) : Prop := ValuationSubringCondition_4 fun L ι _ _ c₀ R => (pts L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.SubmoduleSpanCondition → submonoidInProof_5 L O ((c.factorial * β) ^ c) U
def IntermediateFieldCountableCondition (F : ℕ → ℕ) : Prop := ValuationSubringCondition_4 fun L ι _ _ c₀ R => IntermediateFieldValuationSubring (F R) (matrixPowerSeries c₀ L ι)

end PureShimuraBounds.SubgroupEquivSubCondition
