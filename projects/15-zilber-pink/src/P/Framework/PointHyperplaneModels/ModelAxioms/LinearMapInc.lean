module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Extend
variable (inc : W →ₗ[K] V) (pr : V →ₗ[K] W)

def linearMapInc (f : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + inc ∘ₗ (f - LinearMap.id) ∘ₗ pr
theorem incIdentity_2 (f : W →ₗ[K] W) (v : V) :
    linearMapInc inc pr f v = v + inc (f (pr v) - pr v) := rfl

variable {inc pr}

theorem incIdentity_3 (h : ∀ w, pr (inc w) = w) (f : W →ₗ[K] W) (v : V) :
    pr (linearMapInc inc pr f v) = f (pr v) := by
  rw [incIdentity_2, map_add, h, add_sub_cancel]
theorem incIdentity_4 (h : ∀ w, pr (inc w) = w) (f g : W →ₗ[K] W) (v : V) :
    linearMapInc inc pr f (linearMapInc inc pr g v) = linearMapInc inc pr (f ∘ₗ g) v := by
  rw [incIdentity_2 inc pr f, incIdentity_3 h, incIdentity_2, incIdentity_2,
    LinearMap.comp_apply, add_assoc, ← map_add, sub_add_sub_cancel']
theorem incIdentity (h : ∀ w, pr (inc w) = w) :
    ∃ ρ : (W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v + inc (g (pr v) - pr v) := by
  have inv : ∀ g : W ≃ₗ[K] W,
      linearMapInc inc pr (g : W →ₗ[K] W) ∘ₗ linearMapInc inc pr g.symm.toLinearMap =
        LinearMap.id := fun g => LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, incIdentity_4 h, incIdentity_2]; simp
  refine ⟨{ toFun := fun g => .ofLinearMap _ _ (inv g) (by simpa using inv g.symm)
            map_one' := ?_, map_mul' := fun g k => ?_ }, fun _ _ => rfl⟩
  · ext v; simp [incIdentity_2]
  · ext v; exact (incIdentity_4 h g k v).symm

end Extend

section Frames
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xIdentity_55 (v w : ι → V) (φ ψ : ι → Module.Dual K V)
    (incInProof : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (incInProof_3 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (incInProof_2 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f : V →ₗ[K] V := LinearMap.id + ∑ i, (φ i - ψ i).smulRight (w i - v i)
  have hf : ∀ x, f x = x + ∑ i, (φ i x - ψ i x) • (w i - v i) := fun x => by simp [f]
  have hφ : ∀ j x, φ j (f x) = ψ j x := fun j x => by simp [hf, incInProof, hφw]
  have hψ : ∀ j x, ψ j (f x) = φ j x := fun j x => by simp [hf, incInProof_2, incInProof_3]
  have hinv : Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp only [hφ, hψ]
    rw [hf x, add_assoc, ← Finset.sum_add_distrib, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← add_smul, sub_add_sub_cancel, sub_self, zero_smul]
  refine ⟨.ofInvolutive f hinv, fun i => ?_, fun i x => ?_, fun x h0 h1 => ?_⟩
  · simp [hf, incInProof, incInProof_2]
  · rw [(LinearEquiv.symm_apply_eq _).2 (hinv x).symm]; exact hφ i x
  · simp [hf, h0, h1]
omit [Fintype ι] in
theorem mvPolynomialNeAeval_3 (v : ι → V) (hvImpl : LinearIndependent K v) :
    ∃ φ : ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  choose φ hφ using fun i => LinearMap.exists_extend (Finsupp.lapply i ∘ₗ hvImpl.repr)
  refine ⟨φ, fun i j => ?_⟩
  have := congr($(hφ i) ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩)
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, LinearMap.comp_apply, hvImpl.repr_eq_single j _ rfl, Finsupp.lapply_apply,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl
theorem existsHsurjLinearMap (φ : ι → Module.Dual K V) (hφ : LinearIndependent K φ) :
    ∃ v : ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hs : Function.Surjective (LinearMap.pi φ) := by
    by_contra hns
    rw [← LinearMap.range_eq_top, ← Ne, ← lt_top_iff_ne_top] at hns
    obtain ⟨c, hc0, hc⟩ := (LinearMap.range (LinearMap.pi φ)).exists_le_ker_of_lt_top hns
    have hrel : ∑ i, c (Pi.single i 1) • φ i = 0 := LinearMap.ext fun x => by
      have := hc ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at this
      rw [LinearMap.zero_apply, ← this, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
        ← Pi.single_smul', smul_eq_mul, mul_one, LinearMap.pi_apply]
    refine hc0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hrel i
  choose v hvImpl using fun j => hs (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congr_fun (hvImpl j) i⟩

end Frames

end ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2
