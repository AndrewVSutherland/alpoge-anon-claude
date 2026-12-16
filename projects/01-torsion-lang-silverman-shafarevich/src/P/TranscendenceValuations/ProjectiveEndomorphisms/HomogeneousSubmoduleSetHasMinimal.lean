import P.TranscendenceValuations.ProjectiveEndomorphisms.AddOneMulChooseEqCoeffEqZero
import P.TranscendenceValuations.ProjectiveEndomorphisms.BinaryPolynomial
import P.TranscendenceValuations.ProjectiveEndomorphisms.MvPolynomial
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.X
open MvPolynomial Module Finset
open NumberField Height ProjectiveDynamics.K
noncomputable section
variable {K : Type} [Field K] {N s : ℕ}

theorem null : CharZeroMvPolynomialCondition_43 := fun N => ⟨3 * (N + 1), fun K _ _ s F hs h1 h2 m G hm hG => matrixInProof_125 ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [submoduleInProof_8, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩

theorem logHeightBound_2 [NumberField K] {σ ι : Type} [Fintype σ] [Fintype ι] (y : σ → K) (a : ℕ) (α : ι → σ →₀ ℕ)
    (h : ∀ i, (α i).degree = a) : logHeight (fun i => eval y (monomial (α i) 1)) ≤ a * logHeight y := by
  induction a generalizing α with
  | zero =>
    simp only [Finsupp.degree_eq_zero_iff] at h
    simpa [h] using (logHeight_one (K := K) (ι := ι)).le
  | succ a ih =>
    choose l hl using fun i => Finsupp.ne_iff.1 (show α i ≠ 0 from fun e => by simpa [e] using h i)
    have e := fun i => tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (hl i)))
    have := (logHeight_mul_le _ (y ∘ l)).trans (add_le_add (ih (fun i => α i - Finsupp.single (l i) 1) fun i => by
      have := h i; rw [← e i, map_add, Finsupp.degree_single] at this; omega) (logHeight_comp_le l y))
    rw [Nat.cast_succ, add_one_mul]
    convert this using 2
    funext i
    conv_lhs => rw [← e i, monomial_add_single]
    simp
theorem evalIdentity_296 (Φ : EncPrimrecCondition K N s) (a b : ℕ) (x : MvPolynomialCarrier K N) (p) :
    eval x (gen Φ a b p) = eval (Φ.arithmeticActionImpl x) (monomial p.1.1 1) * eval x (monomial p.2.1 1) := by
  rw [gen, map_mul, aeval_monomial]
  simp [EncPrimrecCondition.arithmeticActionImpl, eval_monomial, map_finsuppProd]

def linearMapAeval : ModelEmbZetaZetaData K N →ₗ[K] (Fin N → K) → K := LinearMap.pi fun a => (aeval (mvPolynomialIsHomogeneous_2 a)).toLinearMap
def IsHomogeneousEvalCondition_4 (k : ℕ) (S : Set (Fin N → K)) : Prop := ∀ G : ModelEmbZetaZetaData K N, G.IsHomogeneous k → (∀ a ∈ S, eval (mvPolynomialIsHomogeneous_2 a) G = 0) → G = 0
theorem IsHomogeneousEvalCondition_4.le {k k' : ℕ} {S : Set (Fin N → K)} (h : IsHomogeneousEvalCondition_4 (k + k') S) : IsHomogeneousEvalCondition_4 k S := fun G h1 h2 =>
  (mul_eq_zero.1 (h _ (h1.mul (isHomogeneous_X_pow 0 k')) fun a ha => by rw [map_mul, h2 a ha, zero_mul])).resolve_right
    (pow_ne_zero _ (X_ne_zero _))
theorem IsHomogeneousEvalCondition_4.valuationIdentity_6 {ι : Type} {k : ℕ} {S : Set (Fin N → K)} (t : Finset ι) (C : ι → Set (Fin N → K)) (h : IsHomogeneousEvalCondition_4 (t.card * k) S)
    (hc : ∀ a ∈ S, ∃ i ∈ t, a ∈ C i) : ∃ i ∈ t, IsHomogeneousEvalCondition_4 k (C i) := by
  simp only [IsHomogeneousEvalCondition_4]
  by_contra! c
  choose! G h1 h2 h3 using c
  refine prod_ne_zero_iff.2 h3 (h _ (by simpa using IsHomogeneous.prod t G _ h1) fun a ha => ?_)
  obtain ⟨i, hi, e⟩ := hc a ha
  rw [map_prod, prod_eq_zero hi (h2 i hi a e)]
theorem mvPolynomialEqZero_14 {E P : Type} [AddCommGroup E] [Module K E] (V : Submodule K E) [FiniteDimensional K V] (ev : E →ₗ[K] P → K)
    (S : Set P) : ∃ Z : Finset P, ↑Z ⊆ S ∧ ∀ q ∈ V, (∀ z ∈ Z, ev q z = 0) → ∀ z ∈ S, ev q z = 0 := by
  classical
  obtain ⟨_, ⟨Z, hZImpl, rfl⟩, m⟩ := IsArtinian.set_has_minimal ((fun Z : Finset P => ⨅ z ∈ Z,
    LinearMap.ker (LinearMap.proj z ∘ₗ ev ∘ₗ V.subtype)) '' {Z | ↑Z ⊆ S}) ⟨_, ∅, by simp, rfl⟩
  refine ⟨Z, hZImpl, fun q hq h z hz => ?_⟩
  have := (eq_of_le_of_not_lt (biInf_mono fun _ => mem_insert_of_mem)
    (m _ ⟨insert z Z, by simpa [Set.insert_subset_iff] using ⟨hz, hZImpl⟩, rfl⟩)).ge (x := ⟨q, hq⟩) (by simpa using h)
  simp only [Submodule.mem_iInf] at this
  exact this z (mem_insert_self _ _)
theorem homogeneousSubmoduleEqSubmodule_2 (k : ℕ) : homogeneousSubmodule (Fin (N + 1)) K k =
    Submodule.span K (Set.range fun α : subringInProof_17 (Fin (N + 1)) k => monomial α.1 (1 : K)) := by
  refine le_antisymm (fun G hG => ?_) (Submodule.span_le.2 (by
    rintro _ ⟨α, rfl⟩; exact isHomogeneous_monomial _ (subringInProof_17.asIdealEqP.1 α.2)))
  exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun α => G.coeff α.1, by
    simpa [smul_monomial] using (gEqSubring hG).symm⟩
instance (k : ℕ) : FiniteDimensional K (homogeneousSubmodule (Fin (N + 1)) K k) :=
  homogeneousSubmoduleEqSubmodule_2 (K := K) k ▸ FiniteDimensional.span_of_finite K (Set.finite_range _)
theorem IsHomogeneousEvalCondition_4.finrankLeMinpoly {k : ℕ} {Z : Finset (Fin N → K)} (h : IsHomogeneousEvalCondition_4 k (Z : Set (Fin N → K))) :
    ProjectiveLineDynamics.finrankLeMinpoly ((homogeneousSubmodule _ K k).map linearMapAeval) Z = (k + N).choose N := by
  rw [ProjectiveLineDynamics.finrankLeMinpoly, ← Submodule.map_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj
    ((injective_iff_map_eq_zero _).2 fun G e => Subtype.ext (h G G.2 fun a ha => congrFun e ⟨a, ha⟩)), homogeneousSubmoduleEqSubmodule_2,
    finrank_span_eq_card, cardEqAdd_12]
  exact (basisMonomials _ K).linearIndependent.comp _ Subtype.val_injective


end
end ProjectiveDynamics.X
