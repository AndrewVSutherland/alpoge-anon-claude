import P.NumberFieldAbc.CharPElimination.MonicEqZero

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private theorem subfieldEqEval_3 {ι : Type} (n : ℕ) (z : ι → WittVectorSubfieldCarrier p)
    (F : MvPolynomial ι (WittVectorSubfieldCarrier p)) {j : ℕ}
    (hj : j < n) :
    ev (PrimeFieldClosure p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (aevalIdentity p (fun _ : ι => n) (PrimeFieldClosure p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : MatrixCoeffCarrier (PrimeFieldClosure p) n ι →+* PrimeFieldClosure p := (ev (PrimeFieldClosure p) (fun _ : ι => n) z :
      MatrixCoeffCarrier (PrimeFieldClosure p) n ι →+* PrimeFieldClosure p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (WittVectorSubfieldCarrier p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ aevalIdentity p (fun _ : ι => n) (PrimeFieldClosure p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (PrimeFieldClosure p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem subfieldEqZero (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p)
    (hx : ∀ i, eval x (mvPolynomialInProof_88 D.den D.num D.ρ i) = 0)
    {G : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.submoduleSubfield_9) :
        ev (PrimeFieldClosure p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (PrimeFieldClosure p) (fun _ : Option (β ⊕ κ) => D.n) D.valueEqZero_46) = aeval fun _ => (0 : PrimeFieldClosure p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, DataImpl.valueEqZero_46, subfieldEqEval_3 _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (PrimeFieldClosure p)).1 hm.1) (mem_support_iff.2 h)
    simp [asIdealEqP] at this
    norm_num at this
  change ((ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (PrimeFieldClosure p) (fun _ : Option (β ⊕ κ) => D.n) D.valueEqZero_46)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem idealBound_10 (b : ℝ) (m : ℕ) : D.isUnitGtElim b ^ m ≤ D.isUnitGtElim (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.mvPolynomialMemIdeal
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.idealBound_5 _ _).trans
        (D.iSupMonoLe (by push_cast; linarith)))

private theorem subfieldEqEval_2 (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p) :
    ev (PrimeFieldClosure p) (fun _ => D.n) x (D.mvPolynomialElimInr D.subfieldInProof_12) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [DataImpl.mvPolynomialElimInr, (D.primeCharP_2 _ hinj).2.2.1 (PrimeFieldClosure p) x, DataImpl.subfieldInProof_12, map_pow, mvPolynomialWittVector,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (subfieldEqEval_3 D.n _ D.den D.nStrictBound)

theorem evalEqZero_46 (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞)
    (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p) (hx : ∀ i, eval x (mvPolynomialInProof_88 D.den D.num D.ρ i) = 0)
    (hkill : SubmoduleSubfieldSubfieldCondition p D.n (3 * D.len) D.k' x
        (mvPolynomialInProof_88 D.den D.num D.ρ) D.surjectiveIffValuation D.eeInProof D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have hpowImpl := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at hpowImpl
  have honeImpl : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ D.len) * D.isUnitGtElim
      (D.polynomialMvPolynomial_7 D.len) :=
    mul_le_mul' le_rfl ((D.idealBound_10 _ _).trans
        (D.iSupMonoLe (by exact_mod_cast D.lenBound))) hpowImpl
  have hQ := lenInProof_12 1 honeImpl (D.subfieldInProof_12 ^ D.mvPolynomialInProof_80) (by rw [map_pow, mul_one])
  have logHeightLeFinrank : ev (PrimeFieldClosure p) (fun _ => D.n) x (D.mvPolynomialElimInr (D.subfieldInProof_12 ^ D.mvPolynomialInProof_80)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (PrimeFieldClosure p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (PrimeFieldClosure p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, hkill s hs, D.subfieldEqZero x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.subfieldEqEval_2] at logHeightLeFinrank
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero logHeightLeFinrank)

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
