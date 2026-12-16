module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section

namespace Arithmetic.V.PointImpl
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem pointEq {u : K} (hu : u ∈ z.A) : z.val u = z.φ ⟨u, hu⟩ := by
  simp [Arithmetic.V.PointImpl.val, hu]

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [z.pointEq z.A.zero_mem]
  exact map_zero z.φ

theorem valuationEqOne : z.val 1 = 1 := by
  rw [z.pointEq z.A.one_mem]
  exact map_one z.φ

theorem padicValNatIdentity (n : ℕ) : z.val (n : K) = n := by
  rw [z.pointEq (natCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_natCast z.φ n)

theorem padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  rw [z.pointEq (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem addNePadicValRat {u v : K} (hu : u ∈ z.A) (hvImpl : v ∈ z.A) : z.val (u + v) = z.val u + z.val v := by
  rw [z.pointEq hu, z.pointEq hvImpl, z.pointEq (z.A.add_mem hu hvImpl), ← map_add]
  rfl

theorem algebraMapInProof_2 {u v : K} (hu : u ∈ z.A) (hvImpl : v ∈ z.A) : z.val (u * v) = z.val u * z.val v := by
  rw [z.pointEq hu, z.pointEq hvImpl, z.pointEq (z.A.mul_mem hu hvImpl), ← map_mul]
  rfl

theorem valuationEqUnder {u : K} (hu : u ∈ z.A) (n : ℕ) : z.val (u ^ n) = z.val u ^ n := by
  rw [z.pointEq hu, z.pointEq (pow_mem hu n), ← map_pow]
  rfl

end Arithmetic.V.PointImpl

namespace Corollaries.GeneratedCotangent.EffectiveFormImpl.MatrixSpanCondition
open MvPolynomial Arithmetic.V.EffectiveForm

theorem abvLeM {F ι : Type} [Field F] {v : AbsoluteValue F ℝ}
    (hvImpl : IsNonarchimedean v) (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (hvImpl a b).trans (max_le ha hb))
    (by simpa using hC) h

theorem natAbsIsNonarchimedean_2 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (c : ℤ) :
    v (c : F) ≤ c.natAbs ∧ (IsNonarchimedean v → v (c : F) ≤ 1) := by
  refine ⟨?_, fun hvImpl => hvImpl.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a)⟩
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem mvPolynomialLeSupport_2 {F σ : Type} [Field F] (v : AbsoluteValue F ℝ) {P : MvPolynomial σ ℤ}
    {g : ℕ} (hP : Bounded g P) (x : σ → F) {N : ℝ} (hN : 1 ≤ N) (hx : ∀ i, v (x i) ≤ N) :
    v (aeval x P) ≤ 2 ^ g * N ^ g ∧ (IsNonarchimedean v → v (aeval x P) ≤ N ^ g) := by
  have inlInr : (0 : ℝ) ≤ N := zero_le_one.trans hN
  have hmono : ∀ a ∈ P.support, v (a.prod fun i k => x i ^ k) ≤ N ^ g := by
    intro a ha
    rw [Finsupp.prod, map_prod]
    calc ∏ i ∈ a.support, v (x i ^ a i) ≤ ∏ i ∈ a.support, N ^ a i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (by positivity) (hx i) _
      _ = N ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ N ^ g := pow_le_pow_right₀ hN ((le_totalDegree ha).trans hP.1)
  have htermImpl : ∀ a ∈ P.support,
      v (aeval x (monomial a (P.coeff a))) ≤ (P.coeff a).natAbs * N ^ g ∧
        (IsNonarchimedean v → v (aeval x (monomial a (P.coeff a))) ≤ N ^ g) := by
    intro a ha
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast]
    have hc := natAbsIsNonarchimedean_2 v (P.coeff a)
    refine ⟨mul_le_mul hc.1 (hmono a ha) (by positivity) (by positivity), fun hvImpl => ?_⟩
    calc v (P.coeff a : F) * v (a.prod fun i k => x i ^ k) ≤ 1 * N ^ g :=
          mul_le_mul (hc.2 hvImpl) (hmono a ha) (by positivity) zero_le_one
      _ = N ^ g := one_mul _
  have hsum : aeval x P = ∑ a ∈ P.support, aeval x (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨?_, fun hvImpl =>
    abvLeM hvImpl _ _ (by positivity) fun a ha => (htermImpl a ha).2 hvImpl⟩
  calc v (∑ a ∈ P.support, aeval x (monomial a (P.coeff a)))
      ≤ ∑ a ∈ P.support, v (aeval x (monomial a (P.coeff a))) := v.sum_le _ _
    _ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) * N ^ g :=
        Finset.sum_le_sum fun a ha => (htermImpl a ha).1
    _ = ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) * N ^ g := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ 2 ^ g * N ^ g := by
        gcongr
        exact_mod_cast hP.2

theorem mvPolynomialIdentity_3 {K F σ : Type} [Field K] [Field F] (φ : Arithmetic.V.PointImpl K F) (x : σ → K)
    (hx : ∀ i, x i ∈ φ.A) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ φ.A ∧ φ.val (aeval x P) = aeval (fun i => φ.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : aeval x (C a) = ((a : K)) := by simp
    have h' : aeval (fun i => φ.val (x i)) (C a) = ((a : F)) := by simp
    rw [h, h']
    refine ⟨intCast_mem φ.A a, ?_⟩
    rw [φ.pointEq (intCast_mem φ.A a)]
    exact (congrArg φ.φ (Subtype.ext (by simp))).trans (map_intCast φ.φ a)
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1Impl, hq2Impl⟩ := hq
    rw [map_add, map_add, ← hp2, ← hq2Impl]
    refine ⟨φ.A.add_mem hp1 hq1Impl, ?_⟩
    rw [φ.pointEq (φ.A.add_mem hp1 hq1Impl), φ.pointEq hp1, φ.pointEq hq1Impl]
    exact map_add φ.φ ⟨_, hp1⟩ ⟨_, hq1Impl⟩
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    rw [map_mul, map_mul, aeval_X, aeval_X, ← hp2]
    refine ⟨φ.A.mul_mem hp1 (hx i), ?_⟩
    rw [φ.pointEq (φ.A.mul_mem hp1 (hx i)), φ.pointEq hp1, φ.pointEq (hx i)]
    exact map_mul φ.φ ⟨_, hp1⟩ ⟨_, hx i⟩

theorem algebraMapEqSum {K F ι : Type} [Field K] [Field F] (φ : Arithmetic.V.PointImpl K F) (s : Finset ι)
    (f : ι → K) (hf : ∀ i, f i ∈ φ.A) :
    (∑ i ∈ s, f i) ∈ φ.A ∧ φ.val (∑ i ∈ s, f i) = ∑ i ∈ s, φ.val (f i) := by
  simpa using mvPolynomialIdentity_3 φ f hf (∑ i ∈ s, X i)

theorem detEqMatrix {K F : Type} [Field K] [Field F] (φ : Arithmetic.V.PointImpl K F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ φ.A) :
    M.det ∈ φ.A ∧ φ.val M.det = (Matrix.of fun i j => φ.val (M i j)).det := by
  let N : Matrix (Fin n) (Fin n) φ.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hN : M.det = φ.A.subtype N.det := by
    rw [RingHom.map_det]
    congr 1
  refine ⟨hN ▸ N.det.2, ?_⟩
  rw [φ.pointEq (hN ▸ N.det.2)]
  have : (⟨M.det, hN ▸ N.det.2⟩ : φ.A) = N.det := Subtype.ext hN
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [N, φ.pointEq (hM i j)]

theorem matrixGtDet {R : Type} [CommRing R] {n : ℕ} {κ : Type} [Fintype κ] (α : Fin n → κ → R)
    (V : κ → Fin n → R) :
    (Matrix.of fun i j => ∑ c, α i c * V c j).det =
      ∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det := by
  classical
  have h : (Matrix.of fun i j => ∑ c, α i c * V c j) = fun i => ∑ c, α i c • V c := by
    ext i j; simp [Finset.sum_apply]
  rw [h]
  have := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun i c => α i c • V c)
  change Matrix.detRowAlternating _ = _
  rw [← AlternatingMap.coe_multilinearMap, this]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem matrixLePow_23 {F κ : Type} [Field F] [Fintype κ] (v : AbsoluteValue F ℝ) {n : ℕ}
    (α : Fin n → κ → F) (V : κ → Fin n → F) {A PrimrecConstCondition : ℝ} (hA0Impl : 0 ≤ A) (hA : ∀ i c, v (α i c) ≤ A)
    (hM0Impl : 0 ≤ PrimrecConstCondition) (hM : ∀ L : Fin n → κ, v (Matrix.of fun i j => V (L i) j).det ≤ PrimrecConstCondition) :
    v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ (Fintype.card κ : ℝ) ^ n * (A ^ n * PrimrecConstCondition) ∧
      (IsNonarchimedean v → v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ A ^ n * PrimrecConstCondition) := by
  have htermImpl : ∀ L : Fin n → κ,
      v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) ≤ A ^ n * PrimrecConstCondition := by
    intro L
    rw [map_mul, map_prod]
    refine mul_le_mul ?_ (hM L) (by positivity) (by positivity)
    calc ∏ i, v (α i (L i)) ≤ ∏ _i : Fin n, A :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hA i _
      _ = A ^ n := by simp
  rw [matrixGtDet]
  refine ⟨?_, fun hvImpl => abvLeM hvImpl _ _ (by positivity) fun L _ => htermImpl L⟩
  calc v (∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det)
      ≤ ∑ L : Fin n → κ, v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) :=
        v.sum_le _ _
    _ ≤ ∑ _L : Fin n → κ, A ^ n * PrimrecConstCondition := Finset.sum_le_sum fun L _ => htermImpl L
    _ = (Fintype.card κ : ℝ) ^ n * (A ^ n * PrimrecConstCondition) := by simp

end Corollaries.GeneratedCotangent.EffectiveFormImpl.MatrixSpanCondition
