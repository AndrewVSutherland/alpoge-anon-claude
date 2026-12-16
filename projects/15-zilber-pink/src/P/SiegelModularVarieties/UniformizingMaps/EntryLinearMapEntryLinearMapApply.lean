import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.StabTrace
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def subringSubalgebra (R : Type) [Field R] : subringInProof_9 g r R →ₗ[R] subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem subringSubalgebraIdentity {R : Type} [Field R] (x y : subringInProof_9 g r R) : subringSubalgebra R x y = bkImpl x y := rfl
theorem negSubSubringEq {R : Type} [Field R] (x y : subringInProof_9 g r R) : bkImpl x y = -bkImpl y x := (neg_sub _ _).symm
theorem valueEqZero_72 {R : Type} [Field R] (x : subringInProof_9 g r R) : bkImpl x x = 0 := sub_self _
theorem castMatrixIdentity (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) : castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrixEqOne (R : Type) [CommRing R] : castMatrix R (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mvPolynomialEqSum_4 {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem tEqPolynomial {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* submoduleAddSubmonoid g}

omit [Group Γ] in
theorem sumIdentity_5 {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem algebraMapMemCompletionIdentityMem (a : ℚ) : (fun _ => a) ∈ aevalEqZero_4 π := (aevalEqZero_4 π).algebraMap_mem a
theorem completionIdentity_2 {f f' : Γ → ℚ} (h : f ∈ aevalEqZero_4 π) (h' : f' ∈ aevalEqZero_4 π) : (fun γ => f γ * f' γ) ∈ aevalEqZero_4 π := mul_mem h h'
theorem addMembership_13 {f f' : Γ → ℚ} (h : f ∈ aevalEqZero_4 π) (h' : f' ∈ aevalEqZero_4 π) : (fun γ => f γ + f' γ) ∈ aevalEqZero_4 π := add_mem h h'
theorem subMembership_20 {f f' : Γ → ℚ} (h : f ∈ aevalEqZero_4 π) (h' : f' ∈ aevalEqZero_4 π) : (fun γ => f γ - f' γ) ∈ aevalEqZero_4 π := sub_mem h h'
theorem rangeIdentity_9 {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def subringMvPolynomial_2 (π : Γ →* submoduleAddSubmonoid g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ aevalEqZero_4 π
theorem castMatrixGt : subringMvPolynomial_2 π fun γ => castMatrix ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem xGt_2 {m n : Type} (x : Matrix m n ℚ) : subringMvPolynomial_2 π fun _ => x := fun _ _ => algebraMapMemCompletionIdentityMem _
theorem subringMvPolynomial_2.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : subringMvPolynomial_2 π x) (h' : subringMvPolynomial_2 π y) :
    subringMvPolynomial_2 π fun γ => x γ * y γ := fun i j => sumIdentity_5 fun l => completionIdentity_2 (h i l) (h' l j)
theorem subringMvPolynomial_2.evalEqZero_3 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : subringMvPolynomial_2 π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ aevalEqZero_4 π) : (fun γ => μ γ (x γ)) ∈ aevalEqZero_4 π := by
  classical
  exact rangeIdentity_9 (sumIdentity_5 fun a : m × n => completionIdentity_2 (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => mvPolynomialEqSum_4 _ _
theorem subringMvPolynomial_2.natDegreeNeEval {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : subringMvPolynomial_2 π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ aevalEqZero_4 π := h.evalEqZero_3 (μ := fun _ => μ) fun _ => algebraMapMemCompletionIdentityMem _

theorem mulEqSum_15 {f : Γ → ℚ} (hf : f ∈ aevalEqZero_4 π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ aevalEqZero_4 π ∧ w k ∈ aevalEqZero_4 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨nonUnitalSubalgebra g, inferInstance, fun k γ => castMatrix ℚ (π γ) a.1 k, fun k γ => castMatrix ℚ (π γ) k a.2,
      fun k => ⟨castMatrixGt _ _, castMatrixGt _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← castMatrixIdentity, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨algebraMapMemCompletionIdentityMem _, algebraMapMemCompletionIdentityMem _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h1Impl, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, h1Impl k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h1Impl, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨completionIdentity_2 (h1 _).1 (h1Impl _).1, completionIdentity_2 (h1 _).2 (h1Impl _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem mulMembership_65 {f : Γ → ℚ} (hf : f ∈ aevalEqZero_4 π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ aevalEqZero_4 π :=
  let ⟨_, _, _, _, h1, h2⟩ := mulEqSum_15 hf
  rangeIdentity_9 (sumIdentity_5 fun k => completionIdentity_2 (h1 k).1 (algebraMapMemCompletionIdentityMem _)) fun γ => h2 γ δ
theorem mulMembership_74 {f : Γ → ℚ} (hf : f ∈ aevalEqZero_4 π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ aevalEqZero_4 π :=
  let ⟨_, _, _, _, h1, h2⟩ := mulEqSum_15 hf
  rangeIdentity_9 (sumIdentity_5 fun k => completionIdentity_2 (algebraMapMemCompletionIdentityMem _) (h1 k).2) fun γ => h2 δ γ
theorem mulIdentity_296 {f : Γ → ℚ} (hf : f ∈ aevalEqZero_4 π) : (fun γ => f γ⁻¹) ∈ aevalEqZero_4 π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : subringMvPolynomial_2 π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (castMatrix ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((xGt_2 _).mul fun i j => castMatrixGt j i).mul (xGt_2 _)
    refine rangeIdentity_9 (h a.1 a.2) fun γ => ?_
    have e : (castMatrix ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact algebraMapMemCompletionIdentityMem a
  | add x y _ _ hx hy => exact addMembership_13 hx hy
  | mul x y _ _ hx hy => exact completionIdentity_2 hx hy
end

theorem co : TorsionPointsImpl := fun _ _ _ _ f hf => by
  refine ⟨mulIdentity_296 hf, fun δ δ' => mulMembership_74 (mulMembership_65 hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := mulEqSum_15 hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem submoduleCondition_52 : SubmoduleCondition_39 := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => mulEqSum_15 (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := tEqPolynomial (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    rangeIdentity_9 (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (sumIdentity_5 fun a => hmul _ (mulMembership_65 (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine rangeIdentity_9 (sumIdentity_5 fun i : Σ a, κ a => hmul _ (mulIdentity_296 (mulMembership_65 (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem arithmeticOrder_2 : SubringSubmoduleCondition_5 := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := tEqPolynomial K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : idealMvPowerSeries_2 g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + castMatrix ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* submoduleAddSubmonoid g} {b : Γ → subringInProof_9 g r ℚ} {c : Γ → subalgebraInProof_3 r ℚ} {B : Submodule ℚ (subringInProof_9 g r ℚ)}
  {L : Sub r}

theorem singleEqAdd (A : SubringSubalgebraSubmoduleStabData π b c B L) {μ : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ aevalEqZero_4 π)
    (h : (fun γ => μ γ (b γ)) ∈ aevalEqZero_4 π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : idealMvPowerSeries_2 g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [mvPolynomialEqSum_4]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.subalgebraEvalGt _ (rangeIdentity_9 (A := Subalgebra.toSubmodule (aevalEqZero_4 π)) (submoduleCondition_52 g Γ π _ (idealMvPowerSeries_2 g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (aevalEqZero_4 π).mul_mem hf hn)
    (fun n hn δ => mulMembership_65 hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (rangeIdentity_9 h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact rangeIdentity_9 ((castMatrixGt.mul (xGt_2 (b δ))) a.1 a.2) fun γ => by rw [A.castGtDistinct.boundedDegree_11, Matrix.add_apply, add_sub_cancel_left]

theorem submoduleLog (A : SubringSubalgebraSubmoduleStabData π b c B L) (l : subalgebraInProof_3 r ℚ →ₗ[ℚ] ℚ) (q : subringInProof_9 g r ℚ →ₗ[ℚ] subringInProof_9 g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ aevalEqZero_4 π) (hn : n ∈ aevalEqZero_4 π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : subringInProof_9 g r ℚ →ₗ[ℚ] subringInProof_9 g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (bkImpl x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (subringSubalgebra ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, subringMvPolynomial_2 π fun γ => castMatrix ℚ (π γ) * b δ := fun δ => castMatrixGt.mul (xGt_2 _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := singleEqAdd A (μ := fun γ => β.flip (castMatrix ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => addMembership_13 (subMembership_20 ((hy δ).natDegreeNeEval (β x)) (mulMembership_65 (hν x) δ)) (hν x))
      (rangeIdentity_9 (subMembership_20 (subMembership_20 (addMembership_13 ((hy δ).evalEqZero_3 (μ := fun γ => ν (γ * δ)) fun x => mulMembership_65 (hν x) δ)
        (subMembership_20 (mulMembership_65 hn δ) hn)) (algebraMapMemCompletionIdentityMem (l (c δ))))
        ((hy δ).evalEqZero_3 (μ := fun γ => q (castMatrix ℚ (π γ) * b δ)) fun x => (hy δ).natDegreeNeEval (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.castGtDistinct.coeffMemW, A.castGtDistinct.boundedDegree_11] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, castMatrixEqOne, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.subalgebraEvalGt _ (rangeIdentity_9 (subMembership_20 (hν x) (algebraMapMemCompletionIdentityMem (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, valueEqZero_72, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (bkImpl x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [negSubSubringEq y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have h6Impl : ∀ γ δ, ν 1 (castMatrix ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.castGtDistinct.coeffMemW, A.castGtDistinct.boundedDegree_11, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.adjoinLeSubmodule γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (castMatrix ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.subalgebraEvalGt (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (castMatrix ℚ (π γ)) - ν 1)
        (rangeIdentity_9 (subMembership_20 (addMembership_13 (algebraMapMemCompletionIdentityMem (n γ)) hn) (mulMembership_74 hn γ)) fun δ => h6Impl γ δ) _ (A.mem δ).1
    linarith [h6Impl γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.finsuppEqAdd_3 l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def submoduleMatrix (π : Γ →* submoduleAddSubmonoid g) (b : Γ → subringInProof_9 g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ aevalEqZero_4 π) ∧
    ∃ n ∈ aevalEqZero_4 π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => algebraMapMemCompletionIdentityMem 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', h1Impl, n', h2', h3Impl⟩ =>
    ⟨ν + ν', fun x => addMembership_13 (h1 x) (h1Impl x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, h3Impl]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => completionIdentity_2 (algebraMapMemCompletionIdentityMem a) (h1 x), a • n, (aevalEqZero_4 π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem asIdealEqP : BinaryPolynomialIsAlgClosedCondition := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, subringMvPolynomial_2 π fun γ => castMatrix ℚ (π γ) * b δ := fun δ => castMatrixGt.mul (xGt_2 _)
  let mm : (Fin r × Fin r) ⊕ (idealMvPowerSeries_2 g × Fin r) × (idealMvPowerSeries_2 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (idealMvPowerSeries_2 g × Fin r) × (idealMvPowerSeries_2 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, mvPolynomialEqSum_4 (l δ), mvPolynomialEqSum_4 (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := idealMvPowerSeries_2 g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, mvPolynomialEqSum_4 (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := submoduleCondition_52 g Γ π (submoduleMatrix π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => completionIdentity_2 hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => mulMembership_65 (h1 x) δ, _,
        addMembership_13 ((hy δ).evalEqZero_3 (μ := fun γ => ν (γ * δ)) fun x => mulMembership_65 (h1 x) δ) (mulMembership_65 h2 δ), fun γ => by
          simp only [h3, A.castGtDistinct.boundedDegree_11, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (subringSubalgebra ℚ).flip (castMatrix ℚ (π γ) * b δ), fun x => (hy δ).natDegreeNeEval ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ subringSubalgebra ℚ x),
            _, algebraMapMemCompletionIdentityMem (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.castGtDistinct.coeffMemW, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, subringSubalgebraIdentity, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (castMatrix ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (castMatrix ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => addMembership_13 (completionIdentity_2 (hy δ _ _) (algebraMapMemCompletionIdentityMem _)) (completionIdentity_2 (hy δ _ _) (algebraMapMemCompletionIdentityMem _)),
            _, completionIdentity_2 (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.castGtDistinct.boundedDegree_11, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact submoduleLog A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := singleEqAdd A hμ (rangeIdentity_9 (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem submoduleConditionSubfieldClosure : TorsionPointsSubmoduleCondition_2 := fun _ => submoduleCondition_52
theorem subfieldClosure : intCard_2 := fun _ _ => asIdealEqP

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
