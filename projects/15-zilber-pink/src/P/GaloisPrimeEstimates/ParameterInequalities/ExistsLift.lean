module

public import P.PrimeDigitModels.StableGLModPrimePower.OnePointZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open RadialMetricAction ResidueGeometry Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section IsUniformLocal
variable {R : Type} [CommRing R] [Fintype R] {E : σ → MixedSampleSpace → R}

theorem updateGt (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    IsUniformLocal fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have hMemInsertSelfIdentity : γ ≠ α := hNeInProof.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, hMemInsertSelfIdentity]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, hMemInsertSelfIdentity] }
  convert hE.comp (uniqueApplySymmApply sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem coordGt_2 (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ) : IsUniformLocal fun ω => (E α ω, E γ ω) := by
  exact hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [hNeInProof.symm])⟩)
end IsUniformLocal

section ZModCarrier
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_liftImpl {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zMod_32 β = zMod_32 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold zMod_32 at h
  have hmodImpl : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hmodImpl)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem zModIdentity_34 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zMod_32 χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [zMod_32, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem isUnitZMod {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have oneDivisibility : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 oneDivisibility).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
end ZModCarrier

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)}

def matrixZMod_5 (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : MixedSampleSpace) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def aevalNeIdeal (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → MixedSampleSpace → ZMod (p ^ n) :=
  update E α (matrixZMod_5 E α γ s)
def mvPolynomialGtBit (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → MixedSampleSpace → ZMod (p ^ n) :=
  update (aevalNeIdeal E α γ s) γ (matrixZMod_5 E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem updateIdentity_5 (s : ZMod p) : aevalNeIdeal E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  unfold aevalNeIdeal matrixZMod_5
  simp only [one_mul]

theorem updateIdentity_16 (hNeInProof : α ≠ γ) (s t : ZMod p) : mvPolynomialGtBit E α γ s t = update (aevalNeIdeal E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * aevalNeIdeal E α γ s γ ω + 1 * aevalNeIdeal E α γ s α ω := by
  unfold mvPolynomialGtBit; congr 1; ext ω
  simp only [aevalNeIdeal, matrixZMod_5, update_self, update_of_ne hNeInProof.symm]
  ring

theorem equivIdentity_17 (hNeInProof : α ≠ γ) (s t : ZMod p) : mvPolynomialGtBit E α γ t s ∘ Equiv.swap α γ = mvPolynomialGtBit E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [mvPolynomialGtBit, aevalNeIdeal, update_of_ne hNeInProof]
  by_cases hγ : δ = γ
  · subst hγ; simp [mvPolynomialGtBit, aevalNeIdeal, update_of_ne hNeInProof]
  simp [mvPolynomialGtBit, aevalNeIdeal, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ)
include hE hNeInProof

omit [Fact p.Prime] in
theorem zModInfty (s : ZMod p) : IsUniformLocal fun ω δ => aevalNeIdeal E α γ s δ ω := by
  rw [updateIdentity_5 (E := E) s]; exact updateGt hE hNeInProof isUnit_one _

theorem equivProdProdProdComm {s t : ZMod p} (h : s ≠ t) : IsUniformLocal fun ω δ => mvPolynomialGtBit E α γ s t δ ω := by
  rw [updateIdentity_16 (E := E) hNeInProof s t]; exact updateGt (zModInfty hE hNeInProof s) hNeInProof.symm (isUnitZMod h) _

variable {W : ResidueGeometry.ResidueGaussianGeometry p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem combIdentity_8 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, subMembership (fun j => w (α, l, j)) m ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.mvPolynomialDvdAeval E w α γ u χ 0 hNeInProof hE h

theorem combIdentity_3 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, subMembership (fun j => w (α, l, j)) (m + 1) ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (aevalNeIdeal E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.mvPolynomialDvdAeval (aevalNeIdeal E α γ s) w α γ u χ' 1 hNeInProof (zModInfty hE hNeInProof s) h
  rw [← key, aevalNeIdeal, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [matrixZMod_5, update_self, update_of_ne hNeInProof.symm, Fin.val_one, pow_one]; ring

theorem combIdentity_7 (s : ZMod p) (h : ∀ l m, subMembership (fun j => w (α, l, j)) m ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ s) w = 𝒥.comb E w := by
  have := combIdentity_8 hE hNeInProof 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← updateIdentity_5] at this

theorem combIdentity_6 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ s) w = 𝒥.comb (mvPolynomialGtBit E α γ s t) w := by
  rw [updateIdentity_16 hNeInProof]; exact (combIdentity_8 (zModInfty hE hNeInProof s) hNeInProof.symm 𝒥 (isUnitZMod hst) 1 h).symm

theorem combIdentity_5 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ t) w = 𝒥.comb (mvPolynomialGtBit E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (equivProdProdProdComm hE hNeInProof hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [combIdentity_6 hE hNeInProof 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [equivIdentity_17 hNeInProof s t]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
