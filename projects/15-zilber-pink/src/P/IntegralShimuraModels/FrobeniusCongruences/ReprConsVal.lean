import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions.valuationSubringArithmeticAction
open Matrix Complex PureShimura.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (MatrixMvPolynomialCondition n ℂ)) {A : FlipCondition n ℂ} {d : ι → ℂ} {w : MatrixMvPolynomialCondition n ℂ} {μ : ℂ} {j k : ι}
theorem mulEqDiagonal_2 (h : ∀ i, A *ᵥ e i = d i • e i) (w : MatrixMvPolynomialCondition n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem reprEqZero (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := mulEqDiagonal_2 e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem ackMembership (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem aEqB_2 {B : FlipCondition n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : Dt} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (MatrixMvPolynomialCondition D.n ℂ)} {σ τ : Fin r} {w : MatrixMvPolynomialCondition D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem finsuppEqSum (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem submoduleInProof_181 {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def colIdentity (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def InlIdentityReprCondition : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def inlIdentity (σ : Fin r) (p : Fin 3 → ℂ) : MatrixMvPolynomialCondition D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem existsExistsSingleCoprime (x : MatrixMvPolynomialCondition D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, inlIdentity e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : InlIdentityReprCondition e)
include h
theorem addIdentity_1225 (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (mulIdentity_3 (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, matrixMapSmulEq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem b2Impl (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, submoduleInProof_181 n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [mulVecDotProductEq, h, submoduleInProof_181 n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact reprEqZero e (h τ) (addIdentity_1225 h τ _ _) (by rw [submoduleInProof_181 n.symm, submoduleInProof_181 (i := (k.1, a)) n.symm, finsuppEqSum, zero_add]; exact (nz q).symm)
  · exact reprEqZero e (h σ) (addIdentity_1225 h σ _ _) (by rw [submoduleInProof_181 s, submoduleInProof_181 (i := (τ, b)) n, finsuppEqSum, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    reprEqZero e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((finsuppEqSum k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, sumIdentity_2, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), matrixMapSmulEq, smul_mulVec, h, finsuppEqSum, smul_smul]
  rw [matrixMapSmulEq, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (b2Impl h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem wEqRepr (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := ackMembership e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem inlIdentityIdentity_12 : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, inlIdentity e σ (p σ)) *ᵥ ∑ σ, inlIdentity e σ (q σ) = ∑ σ, inlIdentity e σ (colIdentity (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, wEqRepr h (fun τ => by
      rw [addIdentity_1225 h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [finsuppEqSum, finsuppEqSum]; norm_num
      · rw [submoduleInProof_181 n, submoduleInProof_181 n, add_zero, zero_smul]) fun τ n => by
      rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b2Impl h n, b2Impl h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [sumIdentity_2, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, finsuppEqSum]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, finsuppEqSum]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [inlIdentity, addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, b2Impl h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [inlIdentity, addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, valueEqZero_5, a, b, hc, colIdentity, cons_val,
    mulVecDotProductEq (e (σ, 0)) (e (σ, 1)), mulVecDotProductEq (e (σ, 2)) (e (σ, 1)), mulVecDotProductEq (e (σ, 2)) (e (σ, 0))]
  module
theorem starRingEndEqNorm (x u v : MatrixMvPolynomialCondition D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := inlIdentityIdentity_12 h
  obtain ⟨x, rfl⟩ := existsExistsSingleCoprime (e := e) x
  obtain ⟨u, rfl⟩ := existsExistsSingleCoprime (e := e) u
  obtain ⟨v, rfl⟩ := existsExistsSingleCoprime (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [inlIdentity, colIdentity, cons_val]; module
theorem mulIdentity_625 (a : Fin r → ℂ) : ∃ Ω : FlipCondition D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := inlIdentityIdentity_12 h
  obtain ⟨Ω, q⟩ : ∃ Ω : FlipCondition D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, inlIdentity e σ (p σ) = ∑ σ, inlIdentity e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, inlIdentity, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := existsExistsSingleCoprime (e := e) x
  obtain ⟨y, rfl⟩ := existsExistsSingleCoprime (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [inlIdentity, colIdentity, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem reprIdentity_40 {Ω : FlipCondition D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [mulVecDotProductEq, mulVec_mulVec, ← c, ← mulVec_mulVec, mulVecDotProductEq x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [mulVecDotProductEq, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact wEqRepr h z fun τ q => by rw [k, b2Impl h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, finsuppEqSum, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem existsEqOrNeOneSmul {g : FlipCondition D.n ℂ} (a : MvPolynomialIsHomogeneousCondition D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, ackMembership e fun ⟨τ, c⟩ q => reprEqZero e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.colIdentity, h, finsuppEqSum, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((finsuppEqSum _ _).symm.trans z)))))
  · exact (submoduleInProof_181 s).trans_ne (nz n).symm

end PureShimura.IntegralExpansions.valuationSubringArithmeticAction
