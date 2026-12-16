module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition5

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Arithmetic.V.EffectiveForm

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem BuchiBound.mono (h : BuchiBound b) (hb : b ≤ b') : BuchiBound b' :=
  fun M hM => h M (hb.trans hM)

theorem MonicPowerfulValuesBound.mono (h : MonicPowerfulValuesBound B) (hB : ∀ g, B g ≤ B' g) :
    MonicPowerfulValuesBound B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem MonicPowerValuesBound.mono (h : MonicPowerValuesBound B) (hB : ∀ g, B g ≤ B' g) :
    MonicPowerValuesBound B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem SeparableSquareValuesBound.mono (h : SeparableSquareValuesBound B) (hB : ∀ g, B g ≤ B' g) : SeparableSquareValuesBound B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem SquareValuesBound.mono (h : SquareValuesBound B) (hB : ∀ g, B g ≤ B' g) :
    SquareValuesBound B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem CubicSquareProgressionBound.mono (h : CubicSquareProgressionBound b) (hb : b ≤ b') :
    CubicSquareProgressionBound b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem FormConditionCondition_2.mono (h : FormConditionCondition_2 F g b) (hb : b ≤ b') : FormConditionCondition_2 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem FormConditionCondition.mono (h : FormConditionCondition F g b) (hb : b ≤ b') :
    FormConditionCondition F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem FinrankCondition_6.mono (h : FinrankCondition_6 F B) (hB : ∀ g, B g ≤ B' g) :
    FinrankCondition_6 F B' := fun g hg => (h g hg).mono (hB g)

theorem FinrankCondition_7.mono (h : FinrankCondition_7 F B)
    (hB : ∀ g, B g ≤ B' g) : FinrankCondition_7 F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem NumberFieldCondition_27.mono (h : NumberFieldCondition_27 B)
    (hB : ∀ g, B g ≤ B' g) : NumberFieldCondition_27 B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem PolynomialNatDegreeCondition_5.mono (h : PolynomialNatDegreeCondition_5 B)
    (hB : ∀ g, B g ≤ B' g) : PolynomialNatDegreeCondition_5 B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem AnchorDistHeightLE.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : AnchorDistHeightLE b T p) (hb : b ≤ b') : AnchorDistHeightLE b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem EuclideanSpaceDistConditionCondition_2.mono (h : EuclideanSpaceDistConditionCondition_2 B) (hB : ∀ g, B g ≤ B' g) : EuclideanSpaceDistConditionCondition_2 B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem EuclideanSpaceDistConditionCondition.mono (h : EuclideanSpaceDistConditionCondition B) (hB : ∀ g, B g ≤ B' g) :
    EuclideanSpaceDistConditionCondition B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem EuclideanSpaceCondition.mono (h : EuclideanSpaceCondition B) (hB : ∀ g, B g ≤ B' g) :
    EuclideanSpaceCondition B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem AnchoredLineCircleOrHeight.mono (h : AnchoredLineCircleOrHeight B) (hB : ∀ g, B g ≤ B' g) :
    AnchoredLineCircleOrHeight B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem AnchoredLineCircleExceptionHeight.mono (h : AnchoredLineCircleExceptionHeight B) (hB : ∀ g, B g ≤ B' g) :
    AnchoredLineCircleExceptionHeight B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem AnchoredLineCircleOrCard.mono (h : AnchoredLineCircleOrCard B) (hB : ∀ g, B g ≤ B' g) :
    AnchoredLineCircleOrCard B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem AnchoredOnAlgebraicCurve.mono (h : AnchoredOnAlgebraicCurve B) (hB : ∀ g, B g ≤ B' g) :
    AnchoredOnAlgebraicCurve B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem AnchoredPorous.mono (h : AnchoredPorous B) (hB : ∀ g, B g ≤ B' g) :
    AnchoredPorous B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem InjectiveExceptionalCondition.mono (h : InjectiveExceptionalCondition B) (hB : ∀ g, B g ≤ B' g) :
    InjectiveExceptionalCondition B' :=
  fun g P h₁ h₂ x y h₃ => exceptionalInProof (h g P h₁ h₂ x y h₃) (hB g)

theorem InjectiveExceptionalCondition_2.mono (h : InjectiveExceptionalCondition_2 B) (hB : ∀ g, B g ≤ B' g) :
    InjectiveExceptionalCondition_2 B' :=
  fun g P h₁ h₂ h₃ x y h₄ => exceptionalInProof (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem ExceptionalCondition.mono (h : ExceptionalCondition b) (hb : b ≤ b') :
    ExceptionalCondition b' :=
  fun x y h₁ h₂ h₃ h₄ => exceptionalInProof (h x y h₁ h₂ h₃ h₄) hb

theorem computableGt_143 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem computableGtAdd_11 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (computableGt_143 hK)

theorem computableGtAdd_18 {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end Corollaries.EffectiveNumberFieldBounds
