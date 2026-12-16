module
public import P.DiophantineApplications.CurveFunctionFields.CorollariesCurvesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Module
open Corollaries.Curves (MatrixIsSymmHermiteHermiteData RelIndexCondition)

namespace CharZeroCorollariesCondition

def CoeffNatDegreeCondition_4 {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem CoeffNatDegreeCondition_4.mono {p : R[X][X]} {a b : ℕ} (h : CoeffNatDegreeCondition_4 p a) (hab : a ≤ b) : CoeffNatDegreeCondition_4 p b :=
  fun i => (h i).trans hab

theorem natDegreeInProof_16 (c : R[X]) : CoeffNatDegreeCondition_4 (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem coeffX_21 : CoeffNatDegreeCondition_4 (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem contentInProof (b : ℕ) : CoeffNatDegreeCondition_4 (0 : R[X][X]) b := fun i => by simp

theorem cEqIntCastCoeffC (z : ℤ) : CoeffNatDegreeCondition_4 (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem CoeffNatDegreeCondition_4.add {p q : R[X][X]} {b : ℕ} (hp : CoeffNatDegreeCondition_4 p b) (hq : CoeffNatDegreeCondition_4 q b) :
    CoeffNatDegreeCondition_4 (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem CoeffNatDegreeCondition_4.intermediateFieldGt {p q : R[X][X]} {b : ℕ} (hp : CoeffNatDegreeCondition_4 p b) (hq : CoeffNatDegreeCondition_4 q b) :
    CoeffNatDegreeCondition_4 (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem sumMembership_65 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, CoeffNatDegreeCondition_4 (f i) b) :
    CoeffNatDegreeCondition_4 (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem CoeffNatDegreeCondition_4.mul {p q : R[X][X]} {a b : ℕ} (hp : CoeffNatDegreeCondition_4 p a) (hq : CoeffNatDegreeCondition_4 q b) :
    CoeffNatDegreeCondition_4 (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem prodMemSum_16 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, CoeffNatDegreeCondition_4 (f i) (b i)) : CoeffNatDegreeCondition_4 (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (natDegreeInProof_16 (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffNatDegreeCondition_4.pow {p : R[X][X]} {a : ℕ} (hp : CoeffNatDegreeCondition_4 p a) (e : ℕ) : CoeffNatDegreeCondition_4 (p ^ e) (e * a) := by
  simpa using prodMemSum_16 (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem detCard_2 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, CoeffNatDegreeCondition_4 (A i j) b) : CoeffNatDegreeCondition_4 A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine sumMembership_65 _ _ fun σ _ => ?_
  have hprodImpl := prodMemSum_16 Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hprodImpl
  simpa using (cEqIntCastCoeffC _).mul hprodImpl

theorem detLeCard_4 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := detCard_2 (A.map C) fun i j => (natDegreeInProof_16 (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem charpolyCard_2 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : CoeffNatDegreeCondition_4 M.charpoly (Fintype.card n * b) := by
  refine detCard_2 _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine CoeffNatDegreeCondition_4.intermediateFieldGt ?_ ((natDegreeInProof_16 _).mono (h i j))
  split_ifs
  · exact coeffX_21.mono (Nat.zero_le _)
  · exact contentInProof _

theorem natDegreeInProof_30 (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : CoeffNatDegreeCondition_4 p b) (hm : p.natDegree ≤ m) :
    CoeffNatDegreeCondition_4 (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine sumMembership_65 _ _ fun e he => ?_
  have hq : CoeffNatDegreeCondition_4 (C c * X) c.natDegree := by simpa using (natDegreeInProof_16 c).mul coeffX_21
  refine ((natDegreeInProof_16 (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)

theorem algebraMapEqAeval_5 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def matrixInProof_674 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem traceEqAeval_16 (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (matrixInProof_674 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.hOneIdentity_2, mul_one, ← algebraMapEqAeval_5, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, matrixInProof_674, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← algebraMapEqAeval_5, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.algebraMapEqAeval_2 a ha, smul_zero]
  · simp

def matrixInProof_733 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem matrixEqOne_142 : (matrixInProof_674 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * matrixInProof_733 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, matrixInProof_733 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.traceEqRepr a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, traceEqAeval_16, Matrix.map_apply, mul_comm]

def matrixDet_21 : k[X] := (matrixInProof_674 𝓑).det

theorem matrixEqAeval_11 :
    (matrixInProof_674 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (matrixDet_21 𝓑) • matrixInProof_733 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (matrixInProof_674 𝓑).adjugate.map ψ = ((matrixInProof_674 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hdetImpl : ψ (matrixDet_21 𝓑) = ((matrixInProof_674 𝓑).map ψ).det := by
    rw [matrixDet_21, RingHom.map_det, RingHom.mapMatrix_apply]
  change (matrixInProof_674 𝓑).adjugate.map ψ = ψ (matrixDet_21 𝓑) • matrixInProof_733 𝓑
  rw [hadj, hdetImpl]
  calc ((matrixInProof_674 𝓑).map ψ).adjugate = ((matrixInProof_674 𝓑).map ψ).adjugate * ((matrixInProof_674 𝓑).map ψ * matrixInProof_733 𝓑) := by
        rw [show (matrixInProof_674 𝓑).map ψ * matrixInProof_733 𝓑 = 1 from matrixEqOne_142 𝓑, Matrix.mul_one]
    _ = ((matrixInProof_674 𝓑).map ψ).det • matrixInProof_733 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem matrixDetNeZero_3 : matrixDet_21 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (matrixEqOne_142 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (matrixInProof_674 𝓑).det = matrixDet_21 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem aevalIdentity_789 (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (matrixDet_21 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((matrixInProof_674 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (matrixEqAeval_11 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← algebraMapEqAeval_5, ← algebraMapEqAeval_5, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)

def mvPolynomialInProof_130 (c : 𝓑.CardCarrier → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.CardCarrier, C (c a) * X ^ (a.2 : ℕ) * (matrixInProof_674 𝓑).adjugate l a.1

theorem aevalIdentity_405 (c : 𝓑.CardCarrier → k) :
    aeval 𝓑.t (matrixDet_21 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (mvPolynomialInProof_130 𝓑 c l) * 𝓑.ω l := by
  simp only [mvPolynomialInProof_130, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := aevalIdentity_789 𝓑 a.1
  calc aeval 𝓑.t (matrixDet_21 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (matrixDet_21 𝓑) * 𝓑.dual a.1) := by
        rw [Corollaries.Curves.MatrixIsSymmHermiteHermiteData.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def matrixInProof_347 (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem aevalIdentity_397 (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (matrixInProof_347 𝓑 q a b) * 𝓑.ω b := by
  simp only [matrixInProof_347, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem charpolyEqZero_2 {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) {D : ℕ}

theorem tableLeMul (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.hTableLeAdd l a b h
    have := hd l
    have := hd a
    omega

theorem matrixLeMul_15 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (matrixInProof_674 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact tableLeMul 𝓑 hd l l' 0

theorem matrixLeAdd_10 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((matrixInProof_674 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (detLeCard_4 _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact matrixLeMul_15 𝓑 hd i j

theorem matrixDetLeAdd (hd : ∀ l, 𝓑.d l ≤ D) : (matrixDet_21 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (detLeCard_4 _ fun i j => matrixLeMul_15 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem mvPolynomialLeAdd_3 (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.CardCarrier, (a.2 : ℕ) ≤ J)
    (c : 𝓑.CardCarrier → k) (l : Fin (𝓑.m + 1)) : (mvPolynomialInProof_130 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact matrixLeAdd_10 𝓑 hd l a.1

theorem matrixLeAdd_2 (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (matrixInProof_347 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (tableLeMul 𝓑 hd l a b))

theorem cardBound_5 (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.CardCarrier + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.CardCarrier := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end CharZeroCorollariesCondition

theorem hspanHcard_2 : CharZeroCorollariesCondition := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, hsmImpl⟩ := hS k K hK t ht
  obtain ⟨-, hspanImpl, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.CardCarrier = g := by rw [← hg, hgen hsmImpl]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ CharZeroCorollariesCondition.cardBound_5 𝓑 l
  have hj : ∀ a : 𝓑.CardCarrier, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspanImpl y hy)
  set Δ := CharZeroCorollariesCondition.matrixDet_21 𝓑 with hPeriodPairIdentity_2
  set M := CharZeroCorollariesCondition.matrixInProof_347 𝓑 (CharZeroCorollariesCondition.mvPolynomialInProof_130 𝓑 c) with hMdefImpl
  set G₀ := M.charpoly.comp (C Δ * X) with univImage_48
  have hΔ : Δ ≠ 0 := CharZeroCorollariesCondition.matrixDetNeZero_3 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, CharZeroCorollariesCondition.aevalIdentity_405, CharZeroCorollariesCondition.aevalIdentity_397]
  have hχ := CharZeroCorollariesCondition.charpolyEqZero_2 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.hOneIdentity_2] using congrFun h 0) hz
  have oneLeExpExp : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [univImage_48, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have hNatDegreeEqAdd : G₀.natDegree = 𝓑.m + 1 := by
    rw [univImage_48, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have hContent : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hNatDegreeEqAdd
    omega
  have hcont : G₀.content ≠ 0 := fun h => hContent (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [oneLeExpExp] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, hNatDegreeEqAdd]
    omega
  · rw [natDegree_primPart, hNatDegreeEqAdd, hm]
  · rw [natDegree_primPart, hNatDegreeEqAdd]
    omega
  · have hcoImpl : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at hcoImpl
        exact (mul_eq_zero.1 hcoImpl.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [hcoImpl, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      CharZeroCorollariesCondition.matrixLeAdd_2 𝓑 hd _
        (CharZeroCorollariesCondition.mvPolynomialLeAdd_3 𝓑 hd hj c) a b
    have hasCompactSupportInProof_8 := CharZeroCorollariesCondition.charpolyCard_2 M hM
    rw [Fintype.card_fin] at hasCompactSupportInProof_8
    have hG := CharZeroCorollariesCondition.natDegreeInProof_30 M.charpoly Δ hasCompactSupportInProof_8
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have hNatDegreeLeG_2 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := CharZeroCorollariesCondition.matrixDetLeAdd 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end Arithmetic.CurveFunctionFields
