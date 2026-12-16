import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.V.EffectiveForm (TangentImpl AevalPderivCondition)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

namespace ArithmeticCondition_391

section cardinalInProof_3

theorem matrixGt_11 {α : Type} {X b : ℕ} : MatrixDerivationCondition X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [supportCoeff]⟩

theorem submoduleMatrixRename {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : MatrixDerivationCondition X b P) : MatrixDerivationCondition X b (rename f P) := by
  classical
  have hn : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem renameEqAlgebraMap {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem aevalIdentity_53 {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem mvPolynomialIdentity_9 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end cardinalInProof_3

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def chartImpl (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem chartInProof_7 (i : σ) : chartImpl (r := r) e i none = .inl i := rfl

theorem chartInProof_6 (i : σ) (j : Fin s) : chartImpl (r := r) e i (some j) = .inl (e j) := rfl

theorem injectiveChart {i : σ} (hi : i ∉ Set.range e) : Function.Injective (chartImpl (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [chartImpl, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def vEqAlgebraicIndependent : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem inlIffRange {i : σ} : (.inl i : σ ⊕ Fin r) ∈ vEqAlgebraicIndependent e ↔ i ∈ Set.range e := by
  simp [vEqAlgebraicIndependent]

theorem inrNotMem_2 (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ vEqAlgebraicIndependent e := by
  simp [vEqAlgebraicIndependent]

def cardLead : Fin s ≃ vEqAlgebraicIndependent (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (inlIffRange e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def matrixCard (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (chartImpl e i) (P i)) ρ

theorem matrixCardEqRename (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : matrixCard e ρ P (.inl i) = rename (chartImpl e i) (P i) := by
  simp [matrixCard, hi]

theorem matrixCardIdentity_4 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    matrixCard e ρ P (.inr k) = ρ k := rfl

theorem factorialCard {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, MatrixDerivationCondition X b (ρ k)) (hP : ∀ i ∉ Set.range e, MatrixDerivationCondition X b (P i)) (l : σ ⊕ Fin r) :
    MatrixDerivationCondition X b (matrixCard e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [matrixCard, Sum.elim_inl, hi, if_true]
      exact matrixGt_11
    · rw [matrixCardEqRename e ρ P hi]
      exact submoduleMatrixRename (injectiveChart e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem uEqZero_2 (hT : TangentImpl ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chartImpl e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (chartImpl e i o) * aeval (x ∘ chartImpl e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [chartInProof_7, chartInProof_6, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem algebraMapGt_7 (hT : TangentImpl ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chartImpl e i) (P i) = 0 ∧ aeval (x ∘ chartImpl e i) (pderiv none (P i)) ≠ 0) :
    AevalPderivCondition (vEqAlgebraicIndependent e) (fun l => map (algebraMap ℤ F) (matrixCard e ρ P l)) x := by
  refine ⟨?_, fun v hv0Impl hvImpl => uEqZero_2 hT (fun i hi => (hP i hi).2) v
    (fun j => hv0Impl _ ((inlIffRange e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((inlIffRange e).2 h)
      rw [aeval_map_algebraMap, matrixCardEqRename e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, matrixCardIdentity_4]
      exact hT.1 k
  · have h := hvImpl (.inl i) fun h => hi ((inlIffRange e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, matrixCardEqRename e ρ P hi] at h
    rwa [aevalIdentity_53 (injectiveChart e hi)] at h
  · have h := hvImpl (.inr k) (inrNotMem_2 e k)
    simpa only [pderiv_map, aeval_map_algebraMap, matrixCardIdentity_4] using h

theorem aevalEqZero_46 (hT : TangentImpl ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem dimInProof_17 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L 3) :
    𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 1) 2 := by
  have h1 : dimInProof a 1 ≤ dimInProof a 2 := dimBound_2 a (by norm_num)
  have h2 : 2 * dimInProof a 2 ≤ dimInProof a 3 := dimBound_6 a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact sizeInProof_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 (by omega)) hs

end ArithmeticCondition_391

open ArithmeticCondition_391 in
theorem fIdentityHstrict : ArithmeticCondition_391 := by
  intro hreg fIdentity isAbovePlace_4 F σ _ _ _ _ a X L r s e ρ P x V A hσ hALeL hX hx hρ hT hstrictImpl hA1 hP
  have hP' : ∀ i ∉ Set.range e, MatrixDerivationCondition X (size L) (P i) ∧ aeval (x ∘ chartImpl e i) (P i) = 0 ∧
      aeval (x ∘ chartImpl e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ chartImpl e i) (pderiv o (P i)) * A k (chartImpl e i o) = 0 := hP
  obtain ⟨germInProof_17, hs₀, -⟩ := fIdentity.2
  haveI : IsEmpty (Fin germInProof_17.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', hzeroImpl⟩ := isAbovePlace_4 ℚ F germInProof_17 a X L Empty (σ ⊕ Fin r) Empty.elim (vEqAlgebraicIndependent e)
    (fun l => rename Sum.inr (matrixCard e ρ P l)) x (by omega) hALeL hX
    (by simpa using nLePow_2 hcard) (fun k => k.elim)
    (fun l => submoduleMatrixRename Sum.inr_injective (factorialCard e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [renameEqAlgebraMap]
      exact algebraMapGt_7 hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have hzPImpl : ∀ i ∉ Set.range e, aeval (ξ ∘ chartImpl e i) (P i) = 0 := fun i hi => by
    have h := hzeroImpl (.inl i) fun h => hi ((inlIffRange e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, matrixCardEqRename e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := hzeroImpl (.inr k) (inrNotMem_2 e k)
    rwa [aeval_rename, Sum.elim_comp_inr, matrixCardIdentity_4] at h
  let j : Fin s ≃ Fin 𝒢.s := (cardLead e).trans ((Equiv.emptySum (Fin germInProof_17.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (cardLead e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun pNat_3 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + dimInProof a 1)
  have hdefImpl : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (dimInProof_17 𝒢 pNat_3) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have htermImpl : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (mvPolynomialIdentity_3 𝒢.z _ hy _).1 (hdefImpl (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, valueEqZero_2]
    rw [mvPolynomialIdentity_9, (algebraMapEqSum 𝒢.z Finset.univ _ fun o _ => htermImpl o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [algebraMapInProof_2 𝒢.z (mvPolynomialIdentity_3 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from hdefImpl (f o)),
      (mvPolynomialIdentity_3 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have mulLeAdd : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun hstrictImpl i) l
  have hu := uEqZero_2 hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [valuationEqOne]
    · simp [h, valueEqZero_2]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (chartImpl e i') (P i') (hzPImpl i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [mulLeAdd l]).trans (aevalEqZero_46 hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end Arithmetic.V.SharpForm
