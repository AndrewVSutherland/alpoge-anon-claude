module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Filter AlgebraicGeometry

namespace NumberFieldAbelianVarietyCondition_8

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem mulIdentity_452 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • mapsToIdentity τ q = mapsToIdentity τ fun j => c * q j := by
  simp only [mapsToIdentity, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem elimEqAdd (q q' : Fin g ⊕ Fin g → ℚ) : mapsToIdentity τ (fun j => q j + q' j) = mapsToIdentity τ q + mapsToIdentity τ q' := by
  simp only [mapsToIdentity, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem addApply_2 {M : ℕ} {p p' : Fin g → ℂ} (h : BijectiveCondition τ M p) (h' : BijectiveCondition τ M p') :
    BijectiveCondition τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← elimEqAdd]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem bijectiveCondition {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : BijectiveCondition τ M p) : BijectiveCondition τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem mulIdentity_819 {M : ℕ} {p : Fin g → ℂ} (h : BijectiveCondition τ M p) : BijectiveCondition τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := mulIdentity_452 (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem mulIdentityCastSmulEqNsmul (m : ℕ) {p : Fin g → ℂ} (h : BijectiveCondition τ 1 p) : BijectiveCondition τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := mulIdentity_452 (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem smulRightInjectiveMulIdentity {w w' : Fin g → ℂ} (h : BijectiveCondition τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    BijectiveCondition τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := mulIdentity_452 (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem zeroSmulZeroApply {M : ℕ} (hNeInProof : ∀ z, expInProof_2 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, expInProof_2 M τ z = κ • expInProof_2 M τ w) ↔ BijectiveCondition τ M (z - w))
    {σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ} {z w w' : Fin g → ℂ} (h : MatrixAlgCondition τ M σ z w) (h' : MatrixAlgCondition τ M σ z w') :
    BijectiveCondition τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have hValueNonneg_22 : κ ≠ 0 := by
    rintro rfl
    apply hNeInProof z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ hValueNonneg_22, one_smul]

theorem hkillSubEqZeroEq {M : ℕ} {K : Type} [Field K] {A : AbelianVariety K} {a : K →+* AlgebraicClosureCarrier} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.points ((algebraMap AlgebraicClosureCarrier ℂ).comp a)} (hU : AbelianVarietyMatrixPointsIntCast A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (hExpNeZero_2 : ∀ z, expInProof_2 M τ z ≠ 0)
    (hExpIdentity_69 : ∀ z w, (∃ κ : ℂ, expInProof_2 M τ z = κ • expInProof_2 M τ w) ↔ BijectiveCondition τ M (z - w))
    (hExpNeZero : ∀ z, expInProof_2 4 τ z ≠ 0)
    (hExpIdentity_70 : ∀ z w, (∃ κ : ℂ, expInProof_2 4 τ z = κ • expInProof_2 4 τ w) ↔ BijectiveCondition τ 4 (z - w))
    (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) (groupInProof_3 : ∀ z, ∃ w, MatrixAlgCondition τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, MatrixAlgCondition τ M σ z₁ w₁ → MatrixAlgCondition τ M σ z₂ w₂ → MatrixAlgCondition τ M σ (z₁ + z₂) (w₁ + w₂))
    (cardBaseChange : ∀ z w, MatrixAlgCondition τ M σ z w → MatrixAlgCondition τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap AlgebraicClosureCarrier ℂ).comp a) = (algebraMap AlgebraicClosureCarrier ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : MatrixAlgCondition τ M σ z w) : A.pointsInProof (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using groupInProof_3
  have hkill : ∀ p, BijectiveCondition τ m p → u p = 0 := hU.high
  have hHEven : ∀ z w, MatrixAlgCondition τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact hkill _ (bijectiveCondition hmM (zeroSmulZeroApply hExpNeZero_2 hExpIdentity_69 h' (hW z)))
  let D : (Fin g → ℂ) →+ A.points ((algebraMap AlgebraicClosureCarrier ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.pointsInProof (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← hHEven _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.atTopAlgebraMap σ h z
    have hp : BijectiveCondition τ 1 (w' - W z) :=
      smulRightInjectiveMulIdentity (zeroSmulZeroApply hExpNeZero hExpIdentity_70 h4 (cardBaseChange _ _ (hW z)))
    show m • (A.pointsInProof (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact hkill _ (mulIdentityCastSmulEqNsmul m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.pointsInProof (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, hHEven z w hzw]

end NumberFieldAbelianVarietyCondition_8

open NumberFieldAbelianVarietyCondition_8 in
public theorem hEvenInProof_2 : FilterConditionCondition_26 := by
  intro schemeInProof_20 reflInProof_15 fieldRangeInProof_4 leMaxRight hEvenInProof_6 memStabilizerIff overInProof_24 hEvenInProof_4
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ K _ _ A a m u G F _ _ j hT hU hmM hG hEvenInProof_5
  obtain ⟨hExpNeZero_2, hExpIdentity_69, hHEven_4, -⟩ := reflInProof_15 g M hM τ hEven hAlg
  obtain ⟨hExpNeZero, hExpIdentity_70, -⟩ := reflInProof_15 g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨hEcImpl, logSc⟩ := leMaxRight g M hM τ hEven hAlg E x hx
  obtain ⟨hAlgebraMapIffValuation_2, -, hψ⟩ := overInProof_24 K A ((algebraMap AlgebraicClosureCarrier ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, MatrixAlgCondition τ M σ z₁ w₁ → MatrixAlgCondition τ M σ z₂ w₂ → MatrixAlgCondition τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact fieldRangeInProof_4 g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v hvImpl => addApply_2 (hvImpl false) (hvImpl true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have cardBaseChange : ∀ σ z w, MatrixAlgCondition τ M σ z w → MatrixAlgCondition τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact fieldRangeInProof_4 g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v hvImpl => mulIdentity_819 (hvImpl ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap AlgebraicClosureCarrier ℂ).comp a) = (algebraMap AlgebraicClosureCarrier ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[AlgebraicClosureCarrier] ℂ, ExpCondition_5 τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((logSc Unit).mono fun z ⟨ev, hvImpl, _⟩ => ⟨ev (), hvImpl ()⟩)
    · haveI := hAlgebraMapIffValuation_2
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, hvImpl⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨matrixInProof_953, hHEven_6, hEvalEqZero_2⟩ := hψ (u z) hd
  let e : F →ₐ[AlgebraicClosureCarrier] ℂ := ev.comp j
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := hEcImpl
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (σ : ℂ →+* ℂ).comp matrixInProof_953 = matrixInProof_953 ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := hHEven_4 σ z
    have hmapImpl := hkillSubEqZeroEq hU hm hmM hExpNeZero_2 hExpIdentity_69 hExpNeZero hExpIdentity_70 σ (hHEven_4 σ) (hsum σ) (cardBaseChange σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp matrixInProof_953 = matrixInProof_953 ↔ w - z ∈ u.ker := by
      rw [← hEvalEqZero_2 (σ : ℂ →+* ℂ) (hσ σ), hmapImpl, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((memStabilizerIff g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hT hG hvImpl hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (j f) ((hEvenInProof_5 (j f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (hEvenInProof_5 y).2 hy
      exact h f
  have hrange : ∀ y, matrixInProof_953 y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((schemeInProof_20 F e).1 (matrixInProof_953 y) fun σ hIntermediateFieldIdentity_2 => RingHom.congr_fun ((key σ).2 hIntermediateFieldIdentity_2) y)
  let ψ : A.functionField →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (matrixInProof_953.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = matrixInProof_953 y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨matrixInProof_953 y, hrange y⟩) : ℂ) = matrixInProof_953 y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.functionField) = (algebraMap AlgebraicClosureCarrier F).comp a := by
    ext c
    apply hinj
    change e (ψ (algebraMap K A.functionField c)) = e (algebraMap AlgebraicClosureCarrier F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun hHEven_6 c
  have hadj : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (schemeInProof_20 Φ (e.comp Φ.val)).1 (e f) fun σ hWittVector_2 => by
      have hfix : (σ : ℂ →+* ℂ).comp matrixInProof_953 = matrixInProof_953 := RingHom.ext fun y => by
        have := hWittVector_2 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  exact ⟨ψ, hEvenInProof_4 K A.functionField F a ψ (fun y hy => Arithmetic.AbelianHeights.toOverSpec K A y hy) hcomp hadj⟩

end Arithmetic.AbelianHeights.Dual
