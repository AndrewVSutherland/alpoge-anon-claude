import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
open AlgebraicFunctionFields.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def wittVector_22 (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem wittVectorEqAeval_3 (f : L) (P : W[X]) : wittVector_22 W f P = aeval f (P.map (algebraMap W K)) := rfl

def evalIdentity_14 (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem evalIdentityEqWittVector (f : L) (P : W[X]) : (evalIdentity_14 W f P : L) = wittVector_22 W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem wittVectorEqAeval_5 (V : OrderEmbOfFinCondition L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    wittVector_22 W f P ∈ V.V ∧ V.polynomialIdentity (wittVector_22 W f P) = aeval (V.polynomialIdentity f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.polynomialIdentityIdentity_2 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : wittVector_22 W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [wittVectorEqAeval_3, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.polynomialIdentityIdentity ha (pow_mem hf n), V.redIdentity_4 hf, V.polynomialIdentityEqAlgebraMap]

theorem polynomialIdentityEqIsLocalRing (V : OrderEmbOfFinCondition L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.polynomialIdentity (∑ i ∈ s, g i) = ∑ i ∈ s, V.polynomialIdentity (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.polynomialIdentityEqZero]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.polynomialIdentityIdentity_2 h1 h2.1, h2.2]⟩

theorem polynomialIdentityNeZero_3 (V : OrderEmbOfFinCondition L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.polynomialIdentity f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.polynomialIdentity (wittVector_22 W f P) ≠ 0 := by
  rw [(wittVectorEqAeval_5 V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem polynomialIdentityEqZero_7 {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', TraceAevalCondition f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : OrderEmbOfFinCondition L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.polynomialIdentity f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, TraceAevalCondition f (w * β a) ((q a).map (algebraMap W K))) (hq0Impl : ∀ a, (q a).map (residue W) = 0) :
    V.polynomialIdentity w = 0 := by
  classical
  set ι := evalIdentity_14 W f with hι
  have htrImpl : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (evalIdentityEqWittVector f _).symm)
  have cardLeOfAddLeRight : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (evalIdentityEqWittVector f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← cardLeOfAddLeRight, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, htrImpl, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have hMc : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have e3Impl : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, hMc, e3Impl]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : wittVector_22 W f p.det * w = ∑ a, wittVector_22 W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← evalIdentityEqWittVector, ← evalIdentityEqWittVector]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have hR0Impl : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, hq0Impl]
  have hD' := wittVectorEqAeval_5 V hf p.det
  have hlhs := V.polynomialIdentityIdentity hD'.1 hw
  rw [h3] at hlhs
  have htermImpl : ∀ a, wittVector_22 W f (R a) * β a ∈ V.V ∧ V.polynomialIdentity (wittVector_22 W f (R a) * β a) = 0 := fun a => by
    have hr := wittVectorEqAeval_5 V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.polynomialIdentityIdentity hr.1 (hβ a), hr.2, hR0Impl, map_zero, zero_mul]
  rw [(polynomialIdentityEqIsLocalRing V _ _ fun a _ => (htermImpl a).1).2, Finset.sum_eq_zero fun a _ => (htermImpl a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (polynomialIdentityNeZero_3 V hf hT hD)

end Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
