module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.OfAdjoinSimpleEqTopTraceTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

def NatDegreeCoeffCondition_15 (p : F[X]) (D : ℕ) (c : ℝ) : Prop :=
  p.natDegree ≤ D ∧ ∀ j, ht (p.coeff j) ≤ c

def NatDegreeCoeffCondition_14 (A : F[X][X]) (algebraMapIdentity_8 Dt : ℕ) (c : ℝ) : Prop :=
  A.natDegree ≤ algebraMapIdentity_8 ∧ ∀ i, NatDegreeCoeffCondition_15 (A.coeff i) Dt c

theorem cNonneg_4 {p : F[X]} {D : ℕ} {c : ℝ} (h : NatDegreeCoeffCondition_15 p D c) : 0 ≤ c :=
  (valueNonneg_2 _).trans (h.2 0)

theorem sumBound_225 {ι : Type} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.log_two_lt_d9
    linarith [addLeLog_2 (g a) (∑ i ∈ s, g i)]

theorem nBound_42 (n : ℕ) : ht (n : F) ≤ n := by
  have h := natAbsBound (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem corollariesCurves_11 {p : F[X]} {D D' : ℕ} {c c' : ℝ} (h : NatDegreeCoeffCondition_15 p D c) (hD : D ≤ D')
    (hc : c ≤ c') : NatDegreeCoeffCondition_15 p D' c' := by
  exact ⟨h.1.trans hD, fun j => (h.2 j).trans hc⟩

theorem corollariesCurves_16 {D : ℕ} {c : ℝ} (hc : 0 ≤ c) : NatDegreeCoeffCondition_15 (0 : F[X]) D c := by
  exact ⟨by simp, fun j => by simp [hc]⟩

theorem coeffC_4 {a : F} {D : ℕ} {c : ℝ} (ha : ht a ≤ c) (hc : 0 ≤ c) :
    NatDegreeCoeffCondition_15 (C a) D c := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp [ha, hc]

theorem natDegreeSubLeMaxLe {p q : F[X]} {D : ℕ} {c c' : ℝ} (hp : NatDegreeCoeffCondition_15 p D c)
    (hq : NatDegreeCoeffCondition_15 q D c') : NatDegreeCoeffCondition_15 (p - q) D (c + c' + 1) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun j => ?_⟩
  rw [coeff_sub]
  have := subLeLog (p.coeff j) (q.coeff j)
  have h2 := Real.log_two_lt_d9
  linarith [hp.2 j, hq.2 j]

theorem natDegreeNegCoeffNeg_4 {p : F[X]} {D : ℕ} {c : ℝ} (hp : NatDegreeCoeffCondition_15 p D c) :
    NatDegreeCoeffCondition_15 (-p) D c := by
  exact ⟨(natDegree_neg p).le.trans hp.1, fun j => by rw [coeff_neg, unfoldLogHeightEq_2]; exact hp.2 j⟩

theorem cNonnegHc_2 {p q : F[X]} {D E : ℕ} {c c' : ℝ} (hp : NatDegreeCoeffCondition_15 p D c)
    (hq : NatDegreeCoeffCondition_15 q E c') : NatDegreeCoeffCondition_15 (p * q) (D + E) ((E + 1) * (c + c' + 1)) := by
  classical
  have hc := cNonneg_4 hp
  have hc' := cNonneg_4 hq
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun j => ?_⟩
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 ≤ E) (fun x _ hx => by
    by_contra hlt
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.1 hlt)), mul_zero]))]
  refine (sumBound_225 _ _).trans ?_
  set S := (Finset.HasAntidiagonal.antidiagonal j).filter (fun x : ℕ × ℕ => x.2 ≤ E) with hS
  have hcard : S.card ≤ E + 1 := by
    have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.2) (s := S)
      (t := Finset.range (E + 1))
      (fun x hx => by
        simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at hx
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun x hx x' hx' hxx => by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).1
        simp only at hxx
        ext <;> omega)
    simpa using this
  calc ∑ x ∈ S, (ht (p.coeff x.1 * q.coeff x.2) + 1)
      ≤ ∑ _x ∈ S, (c + c' + 1) :=
        Finset.sum_le_sum fun x _ => by
          linarith [mulLeAdd_2 (p.coeff x.1) (q.coeff x.2), hp.2 x.1, hq.2 x.2]
    _ = (S.card : ℝ) * (c + c' + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E + 1) * (c + c' + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hcard

theorem mapNatCastNatDegreeCMulLe {p : F[X]} {D : ℕ} {c : ℝ} (n : ℕ) (hp : NatDegreeCoeffCondition_15 p D c) :
    NatDegreeCoeffCondition_15 ((n : F[X]) * p) D (c + n) := by
  have hC : ((n : F[X])) = C (n : F) := (map_natCast C n).symm
  rw [hC]
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_C_mul]
  linarith [mulLeAdd_2 (n : F) (p.coeff j), nBound_42 (F := F) n, hp.2 j]

theorem sumMemCard_5 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, NatDegreeCoeffCondition_15 (f i) D c) : NatDegreeCoeffCondition_15 (∑ i ∈ s, f i) D (s.card * (c + 1)) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (sumBound_225 _ _).trans ?_
  have : ∑ i ∈ s, (ht ((f i).coeff j) + 1) ≤ ∑ _i ∈ s, (c + 1) :=
    Finset.sum_le_sum fun i hi => by linarith [(h i hi).2 j]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem prodMemCard_5 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, NatDegreeCoeffCondition_15 (f i) D c) :
    NatDegreeCoeffCondition_15 (∏ i ∈ s, f i) (s.card * D) ((2 * D + 4) ^ s.card * (c + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero, one_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_one]
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := cNonnegHc_2 h1 (h a (Finset.mem_insert_self a s))
    refine corollariesCurves_11 h2 (by rw [add_mul, one_mul]) ?_
    have hX : (1 : ℝ) ≤ (2 * D + 4) ^ s.card := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.2 hX)) (by linarith : (0 : ℝ) ≤ c + 1),
      mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ c + 1)]

theorem detFactorial {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, NatDegreeCoeffCondition_15 (M i j) D c) :
    NatDegreeCoeffCondition_15 M.det (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.det_apply]
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine sumMemCard_5 _ _ fun σ _ => ?_
  have hp : NatDegreeCoeffCondition_15 (∏ i, M (σ i) i) (k * D) ((2 * D + 4) ^ k * (c + 1)) := by
    have := prodMemCard_5 (Finset.univ : Finset (Fin k)) (fun i => M (σ i) i) hc
      (fun i _ => h (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact natDegreeNegCoeffNeg_4 hp

theorem adjugateFactorial_2 {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, NatDegreeCoeffCondition_15 (M i j) D c) (i j : Fin k) :
    NatDegreeCoeffCondition_15 (M.adjugate i j) (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.adjugate_apply]
  refine detFactorial _ hc fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rcases eq_or_ne b i with hb | hb
    · subst hb
      rw [Pi.single_eq_same, ← C_1]
      exact coeffC_4 (by simpa using hc) hc
    · rw [Pi.single_eq_of_ne hb]
      exact corollariesCurves_16 hc
  · exact h a b

theorem cNonnegHc {A B : F[X][X]} {algebraMapIdentity_8 Dt MoreCondition Et : ℕ} {c c' : ℝ} (hA : NatDegreeCoeffCondition_14 A algebraMapIdentity_8 Dt c)
    (hB : NatDegreeCoeffCondition_14 B MoreCondition Et c') :
    NatDegreeCoeffCondition_14 (A * B) (algebraMapIdentity_8 + MoreCondition) (Dt + Et) ((algebraMapIdentity_8 + MoreCondition + 1) * ((Et + 1) * (c + c' + 1) + 1)) := by
  have hc := cNonneg_4 (hA.2 0)
  have hc' := cNonneg_4 (hB.2 0)
  have hdegImpl : (A * B).natDegree ≤ algebraMapIdentity_8 + MoreCondition :=
    natDegree_mul_le.trans (add_le_add hA.1 hB.1)
  refine ⟨hdegImpl, fun i => ?_⟩
  have hx : 0 ≤ (Et + 1 : ℝ) * (c + c' + 1) := by positivity
  rcases le_or_gt i (algebraMapIdentity_8 + MoreCondition) with hi | hi
  · rw [coeff_mul]
    refine corollariesCurves_11 (sumMemCard_5 _ _ fun (x : ℕ × ℕ) _ => cNonnegHc_2 (hA.2 x.1) (hB.2 x.2))
      le_rfl ?_
    rw [Finset.Nat.card_antidiagonal]
    have : ((i + 1 : ℕ) : ℝ) ≤ (algebraMapIdentity_8 + MoreCondition + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hdegImpl.trans_lt hi)]
    exact corollariesCurves_16 (by positivity)

theorem natDegreeCMulLeCoeffCMul {p : F[X]} {A : F[X][X]} {D algebraMapIdentity_8 Dt : ℕ} {c c' : ℝ}
    (hp : NatDegreeCoeffCondition_15 p D c) (hA : NatDegreeCoeffCondition_14 A algebraMapIdentity_8 Dt c') :
    NatDegreeCoeffCondition_14 (C p * A) algebraMapIdentity_8 (D + Dt) ((Dt + 1) * (c + c' + 1)) :=
  ⟨(natDegree_C_mul_le p A).trans hA.1, fun i => by
    rw [coeff_C_mul]; exact cNonnegHc_2 hp (hA.2 i)⟩

theorem sumMemCard_3 {ι : Type} (s : Finset ι) (f : ι → F[X][X]) {algebraMapIdentity_8 Dt : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, NatDegreeCoeffCondition_14 (f i) algebraMapIdentity_8 Dt c) :
    NatDegreeCoeffCondition_14 (∑ i ∈ s, f i) algebraMapIdentity_8 Dt (s.card * (c + 1)) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => by
    rw [finsetSum_coeff]; exact sumMemCard_5 s _ fun i hi => (h i hi).2 j⟩

end PairFilterLogUpdateCommData

section Trace
variable {F : Type} [Field F]

def rangeNatDegree_6 (P A : F[X][X]) : F[X] :=
  ∑ i ∈ Finset.range P.natDegree, ((X ^ i * A) %ₘ P).coeff i

theorem aevalIdentity_472 {K : Type} [Field K] [Algebra F K] (t : K) (r : F[X]) :
    ((aeval (AdjoinSimple.gen F t) r : F⟮t⟯) : K) = aeval t r := by
  have h := aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) r
  simp only [IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
  exact h.symm

theorem traceEqAeval_4 {K : Type} [Field K] [Algebra F K] {P : F[X][X]} {t y : K}
    (hM : IsModel P t y) (hm : P.Monic) (A : F[X][X]) :
    ((Algebra.trace F⟮t⟯ K
      (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) : F⟮t⟯) : K) =
      aeval t (rangeNatDegree_6 P A) := by
  classical
  set φ : F[X] →+* K := (aeval t : F[X] →ₐ[F] K).toRingHom
  set ψ : F[X] → F⟮t⟯ := fun r => aeval (AdjoinSimple.gen F t) r
  have hψφ : ∀ r, ((ψ r : F⟮t⟯) : K) = φ r := fun r => aevalIdentity_472 t r
  have hE : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hn : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hy : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  set pb := PowerBasis.ofAdjoinSimpleEqTop hy hE
  have hdim : pb.dim = P.natDegree := by rw [hM.natDegree_eq, pb.finrank]
  have hgen : pb.gen = y := PowerBasis.ofAdjoinSimpleEqTop_gen hy hE
  have hrepr : ∀ (R : F[X][X]), R.natDegree < P.natDegree → ∀ i : Fin pb.dim,
      pb.basis.repr (R.eval₂ φ y) i = ψ (R.coeff i) := by
    intro R hR i
    have hsum : R.eval₂ φ y = ∑ j : Fin pb.dim, ψ (R.coeff j) • pb.basis j := by
      rw [eval₂_eq_sum_range' φ (hdim ▸ hR), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
      change φ _ * y ^ (j : ℕ) = algebraMap F⟮t⟯ K (ψ _) * y ^ (j : ℕ)
      rw [← hψφ]
      rfl
    rw [hsum, pb.basis.repr_sum_self]
  have oneLeExpExp : P.eval₂ φ y = 0 := hM.root
  have hP1 : P ≠ 1 := by
    rintro rfl
    simpa using hM.natDegree_pos
  have hmul : ∀ i : ℕ, A.eval₂ φ y * y ^ i = ((X ^ i * A) %ₘ P).eval₂ φ y := by
    intro i
    have h := modByMonic_add_div (X ^ i * A) P
    conv_lhs => rw [← eval₂_X_pow (f := φ) (x := y) (n := i), mul_comm, ← eval₂_mul, ← h]
    rw [eval₂_add, eval₂_mul, oneLeExpExp, zero_mul, add_zero]
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have htermImpl : ∀ i : Fin pb.dim, pb.basis.repr (A.eval₂ φ y * pb.basis i) i =
      ψ (((X ^ (i : ℕ) * A) %ₘ P).coeff i) := by
    intro i
    rw [PowerBasis.coe_basis, hgen]
    simp only
    rw [hmul, hrepr _ (natDegree_modByMonic_lt _ hm hP1)]
  simp only [htermImpl]
  rw [rangeNatDegree_6, map_sum, IntermediateField.coe_sum, ← hdim,
    ← Fin.sum_univ_eq_sum_range (fun i => aeval t (((X ^ i * A) %ₘ P).coeff i))]
  exact Finset.sum_congr rfl fun i _ => hψφ _

end Trace

section natTrailingDegreeInProof
variable {F : Type} [Field F] [NumberField F]

theorem powEqCoeff_3 {R : Type} [CommRing R] [Nontrivial R] {P : R[X]} (hm : P.Monic)
    (hn : 0 < P.natDegree) (m : ℕ) :
    X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P := by
  have hdegImpl : (X ^ m %ₘ P).degree < P.natDegree := by
    rw [← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm
  have hlt : (X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P).degree <
      P.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)).eq_or_lt with h | h
    · have hk' : k = P.natDegree - 1 := by omega
      rw [← h, hm.coeff_natDegree, hk', mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_degree_lt
        (hdegImpl.trans_le (by exact_mod_cast (by omega : P.natDegree ≤ k))), mul_zero, sub_zero]
  have hdivImpl := modByMonic_add_div (X ^ m) P
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := X * (X ^ m %ₘ P) -
    C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P), (modByMonic_eq_self_iff hm).2 hlt]
  exact ⟨X * (X ^ m /ₘ P) + C ((X ^ m %ₘ P).coeff (P.natDegree - 1)),
    by linear_combination (-X) * hdivImpl⟩

theorem coeffInProof_44 {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic) (hn : 0 < P.natDegree)
    (hdegImpl : DegreeLe P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (hH0 : 0 ≤ H)
    (m i : ℕ) :
    NatDegreeCoeffCondition_15 ((X ^ m %ₘ P).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : ∀ k : ℕ, (0 : ℝ) ≤ (2 * g + 6) ^ k * (1 + H) := fun k =>
    mul_nonneg (pow_nonneg (by linarith) k) (by linarith)
  induction m generalizing i with
  | zero =>
    have h1 : (X ^ 0 : F[X][X]) %ₘ P = 1 := by
      rw [pow_zero, modByMonic_eq_self_iff hm, degree_one, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [h1, coeff_one]
    split_ifs
    · have h := coeffC_4 (F := F) (a := 1) (D := 0 * g) (c := (2 * g + 6) ^ 0 * (1 + H))
        (by rw [singleIdentity_7]; exact hpos 0) (hpos 0)
      rwa [C_1] at h
    · exact corollariesCurves_16 (hpos 0)
  | succ m ih =>
    rw [powEqCoeff_3 hm hn m, coeff_sub, coeff_C_mul]
    have hc := ih (P.natDegree - 1)
    have hPi : NatDegreeCoeffCondition_15 (P.coeff i) g H := ⟨hdegImpl.2 i, hH i⟩
    have hprodImpl := cNonnegHc_2 hc hPi
    have hb : (1 : ℝ) ≤ (2 * g + 6) ^ m := one_le_pow₀ (by linarith)
    have hX : NatDegreeCoeffCondition_15 ((X * (X ^ m %ₘ P)).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact corollariesCurves_16 (hpos m)
      | succ i => rw [coeff_X_mul]; exact ih i
    have hmgImpl : m * g ≤ (m + 1) * g := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hAddEqAddMul_2 : m * g + g ≤ (m + 1) * g := by rw [add_mul, one_mul]
    have hs := natDegreeSubLeMaxLe (corollariesCurves_11 hX hmgImpl le_rfl) (corollariesCurves_11 hprodImpl hAddEqAddMul_2 le_rfl)
    refine corollariesCurves_11 hs le_rfl ?_
    set X' := (2 * (g : ℝ) + 6) ^ m * (1 + H) with hX'
    have hu : 1 + H ≤ X' := by nlinarith
    have h1 : (1 : ℝ) ≤ X' := by linarith
    rw [pow_succ, mul_comm ((2 * (g : ℝ) + 6) ^ m) _, mul_assoc, ← hX']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1)
      (by linarith : (0 : ℝ) ≤ X' - (1 + H))]

theorem coeffEqRange_10 {R : Type} [CommRing R] {P A : R[X]} {algebraMapIdentity_8 : ℕ}
    (hA : A.natDegree ≤ algebraMapIdentity_8) (i k : ℕ) :
    ((X ^ i * A) %ₘ P).coeff k =
      ∑ j ∈ Finset.range (algebraMapIdentity_8 + 1), A.coeff j * (X ^ (i + j) %ₘ P).coeff k := by
  have hsum : X ^ i * A = ∑ j ∈ Finset.range (algebraMapIdentity_8 + 1), A.coeff j • X ^ (i + j) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, pow_add]; ring
  rw [hsum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul]

theorem natDegreeInProof_17 {P A : F[X][X]} {g algebraMapIdentity_8 Dt : ℕ} {H c : ℝ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (hdegImpl : DegreeLe P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hH0 : 0 ≤ H) (hA : NatDegreeCoeffCondition_14 A algebraMapIdentity_8 Dt c) :
    NatDegreeCoeffCondition_15 (rangeNatDegree_6 P A) (Dt + (P.natDegree + algebraMapIdentity_8) * g)
      ((P.natDegree + 1) * (algebraMapIdentity_8 + 2) * ((P.natDegree + algebraMapIdentity_8) * g + 2) *
        (2 * g + 6) ^ (P.natDegree + algebraMapIdentity_8) * (c + H + 2)) := by
  have hc : 0 ≤ c := cNonneg_4 (hA.2 0)
  set n := P.natDegree with hn'
  set b : ℝ := (2 * g + 6) ^ (n + algebraMapIdentity_8) with hb'
  have hb : 1 ≤ b := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hrem : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (algebraMapIdentity_8 + 1),
      NatDegreeCoeffCondition_15 ((X ^ (i + j) %ₘ P).coeff i) ((n + algebraMapIdentity_8) * g) (b * (1 + H)) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    refine corollariesCurves_11 (coeffInProof_44 hm hn hdegImpl hH hH0 (i + j) i)
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have hg : (1 : ℝ) ≤ 2 * g + 6 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) (by linarith)
  have hinner : ∀ i ∈ Finset.range n, NatDegreeCoeffCondition_15 (((X ^ i * A) %ₘ P).coeff i) (Dt + (n + algebraMapIdentity_8) * g)
      ((algebraMapIdentity_8 + 1) * ((((n + algebraMapIdentity_8) * g : ℕ) + 1) * (c + b * (1 + H) + 1) + 1)) := by
    intro i hi
    rw [coeffEqRange_10 hA.1]
    have h := sumMemCard_5 (Finset.range (algebraMapIdentity_8 + 1)) _
      (fun j hj => cNonnegHc_2 (hA.2 j) (hrem i hi j hj))
    rwa [Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  have coeffInProof_52 := sumMemCard_5 (Finset.range n) _ hinner
  rw [Finset.card_range] at coeffInProof_52
  unfold rangeNatDegree_6
  refine corollariesCurves_11 coeffInProof_52 le_rfl ?_
  push_cast
  set Q : ℝ := ((n : ℝ) + algebraMapIdentity_8) * g with hQ
  have hAevalGtElim : 0 ≤ Q := by positivity
  set Z : ℝ := (Q + 2) * b * (c + H + 2) with hZImpl
  have h1 : c + b * (1 + H) + 1 ≤ b * (c + H + 2) := by nlinarith
  have h2 : 1 ≤ b * (c + H + 2) := by nlinarith
  have hT : (Q + 1) * (c + b * (1 + H) + 1) + 1 ≤ Z := by
    rw [hZImpl, mul_assoc]; nlinarith
  have hZ1 : 1 ≤ Z := by
    have : 2 ≤ Q + 2 := by linarith
    rw [hZImpl, mul_assoc]; nlinarith
  have hS : ((algebraMapIdentity_8 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1 ≤ (algebraMapIdentity_8 + 2) * Z := by
    nlinarith [(Nat.cast_nonneg algebraMapIdentity_8 : (0 : ℝ) ≤ algebraMapIdentity_8)]
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (((algebraMapIdentity_8 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1)
      ≤ n * ((algebraMapIdentity_8 + 2) * Z) := mul_le_mul_of_nonneg_left hS hn0Impl
    _ ≤ (n + 1) * ((algebraMapIdentity_8 + 2) * Z) := by nlinarith [(Nat.cast_nonneg algebraMapIdentity_8 : (0 : ℝ) ≤ algebraMapIdentity_8)]
    _ = _ := by rw [hZImpl]; ring

theorem sumLeLog_17 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (f a) (∑ i ∈ s, f i)]

omit [NumberField F] in
theorem coeffEqRange_16 (D Q : F[X]) (j : ℕ) :
    (D * Q).coeff (j + D.natTrailingDegree) =
      ∑ i ∈ Finset.range (j + 1), D.coeff (D.natTrailingDegree + i) * Q.coeff (j - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (j + D.natTrailingDegree).succ = D.natTrailingDegree + (j + 1) := by omega
  rw [h, Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range D.natTrailingDegree,
      D.coeff k * Q.coeff (j + D.natTrailingDegree - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hk), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

theorem rangeEqPow_23 (j : ℕ) :
    ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - (i + 1)) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range j, (2 : ℝ) ^ (j + 1 - (i + 1 + 1)) = 2 ^ (j - (i + 1)) := by
      intro i _
      congr 1
      omega
    rw [Finset.sum_congr rfl h, ih, show j + 1 - (0 + 1) = j by omega, pow_succ]
    ring

theorem natTrailingDegreeCoeff {D N Q : F[X]} {e : ℕ} {c c' : ℝ} (hD0 : D ≠ 0)
    (hD : ∀ j, ht (D.coeff j) ≤ c) (hN : ∀ j, ht (N.coeff j) ≤ c') (hQ : Q.natDegree ≤ e)
    (hQMembership_2 : D * Q = N) : NatDegreeCoeffCondition_15 Q e (2 ^ e * (c' + (e + 1) * (c + 1) + 1)) := by
  set v := D.natTrailingDegree with hvImpl
  have hd : D.coeff v ≠ 0 := mt trailingCoeff_eq_zero.mp hD0
  have hc : 0 ≤ c := (valueNonneg_2 _).trans (hD 0)
  have hc' : 0 ≤ c' := (valueNonneg_2 _).trans (hN 0)
  set K := c' + (e + 1) * (c + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have key : ∀ j, j ≤ e → ht (Q.coeff j) ≤ 2 ^ j * K := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    have hidImpl := coeffEqRange_16 D Q j
    rw [hQMembership_2, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero] at hidImpl
    set S := ∑ i ∈ Finset.range j, D.coeff (v + (i + 1)) * Q.coeff (j - (i + 1)) with hS
    have hQj : Q.coeff j = (N.coeff (j + v) - S) / D.coeff v := by
      rw [eq_div_iff hd, hidImpl]
      ring
    have hSLeMul : ht S ≤ ∑ i ∈ Finset.range j, (c + 2 ^ (j - (i + 1)) * K + Real.log 2) := by
      refine (sumLeLog_17 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have h1 := mulLeAdd_2 (D.coeff (v + (i + 1))) (Q.coeff (j - (i + 1)))
      have h2 := ih (j - (i + 1)) (by omega) (by omega)
      linarith [hD (v + (i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, rangeEqPow_23,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hSLeMul
    have h1 := logBound_11 (N.coeff (j + v) - S) (D.coeff v)
    have h2 := subLeLog (N.coeff (j + v)) S
    have hje : (j : ℝ) + 1 ≤ e + 1 := by exact_mod_cast (by omega : j + 1 ≤ e + 1)
    have hprodImpl : ((j : ℝ) + 1) * (c + Real.log 2) ≤ (e + 1) * (c + 1) :=
      mul_le_mul hje (by linarith) (by positivity) (by positivity)
    rw [hQj]
    nlinarith [hN (j + v), hD v]
  refine ⟨hQ, fun j => ?_⟩
  by_cases hj : j ≤ e
  · exact (key j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hK0)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), valueEqZero_19]
    positivity

end natTrailingDegreeInProof

end Corollaries.Curves.OfAdjoinSimpleEqTopTraceTheory
