import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.PairIdentitySubmoduleMatrix
import P.MumfordTateHeights.EffectiveLieBounds.Submodule

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.BaseSubalgebraCondition
open SiegelModularVarieties Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem modelGt {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.ModelInProof X θ 𝒯) (e : κ' ≃ κ) :
    ∃ finiteSet, F.ModelInProof X (fun p i => θ p (e i)) finiteSet := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.aevalIdentity_3 τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, mvPolynomialSubring⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun mvPolynomialSubring (e i)⟩
theorem finsuppIdentity_7 {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open OptimalSubvarieties in
theorem matrixGt_7 (sizeInProof : LieIntegralBoundCondition) {g r M : ℕ} {𝒯 finiteSet} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (minpolyIdentity : F.ModelInProof (detEqUniv g r) (co M) finiteSet) :
    ∃ (D : distLeAdd g r M ⊥) (e : Fin D.n ≃ elimAddCases g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (elimAddCases g r M)).symm
  have s0 : ∀ S ∈ (⊥ : OptimalSubvarieties.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : elimAddCases g r M → ℂ, optionEquivLeftEqZero (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [optionEquivLeftEqZero]
  obtain ⟨hMinpolyIdentityPar, m₁⟩ := modelGt minpolyIdentity e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, hMinpolyIdentityPar, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((sizeInProof g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := submoduleInProof_8.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [distBound_6]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [submoduleMatrix_6] using h
      obtain ⟨s, s0, h⟩ := ((submoduleInProof_8.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [distBound_6] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := finsuppIdentity_7 _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def existsNontriviallyNormedFieldIs {g r : ℕ} (i : idealMvPowerSeries_2 (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((OptimalSubvarieties.e3Impl g r).symm i)
open OptimalSubvarieties in
theorem subalgebraEqPow {g r : ℕ} (t c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) (i j : idealMvPowerSeries_2 (g + r)) :
    analyticAtIdentity c a (v * (t • 1 : subalgebraInProof_3 r ℚ)) ((t • 1 : subalgebraInProof_3 r ℚ)ᵀ * S * (t • 1 : subalgebraInProof_3 r ℚ)) i j = t ^ (existsNontriviallyNormedFieldIs j - existsNontriviallyNormedFieldIs i) * analyticAtIdentity c a v S i j := by
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  simp only [analyticAtIdentity, PolynomialBounds.fromBlocksIdentity_4, existsNontriviallyNormedFieldIs, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open OptimalSubvarieties in
theorem aMemSubmodule_13 (m1 : SubringSubalgebraCondition) (pu : MatrixPullCondition) {g r : ℕ} {N ω : ℕ} (inlInr_2 : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, LowLieCondition A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : matrixSymplecticGroup (g + r) ℤ, B = derivationInProof Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ natDegreeNeEval_2 ((N : ℚ) • 1 : subalgebraInProof_3 r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ natDegreeNeEval_2 ((N : ℚ) • 1 : subalgebraInProof_3 r ℚ) 𝔥 ∧
      ∃ Z : matrixSymplecticGroup (g + r) ℤ, B = derivationInProof Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (existsNontriviallyNormedFieldIs j - existsNontriviallyNormedFieldIs i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, analyticAtIdentity c a (v * ((N : ℚ) • 1 : subalgebraInProof_3 r ℚ)) (((N : ℚ) • 1 : subalgebraInProof_3 r ℚ)ᵀ * S * ((N : ℚ) • 1 : subalgebraInProof_3 r ℚ)) =
    Φ (analyticAtIdentity c a v S) := fun c a v S => Matrix.ext (subalgebraEqPow _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, z1Impl, z2Impl⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (PolynomialBounds.aevalIff_7 m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (existsNontriviallyNormedFieldIs j - existsNontriviallyNormedFieldIs i) * Z i j, by ext; simp [Φ, z1Impl, derivationInProof], fun i j => ?_⟩
  have : existsNontriviallyNormedFieldIs j ≤ 2 := by unfold existsNontriviallyNormedFieldIs; rcases (e3Impl g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast inlInr_2) (by omega)) (z2Impl i j) (abs_nonneg _) (by positivity)
end MixedSiegelBounds.BaseSubalgebraCondition
