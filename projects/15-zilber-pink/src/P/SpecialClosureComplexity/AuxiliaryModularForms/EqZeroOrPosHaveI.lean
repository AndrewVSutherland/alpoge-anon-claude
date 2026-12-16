import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.SpecialClosureComplexity
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff)
open E (snocLast subfieldInProof_2 canonicalHeights_3)

section apprInProof
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem matrixMulApply_17 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : FlipCondition m ℚ_[l]} (hA : MvPolynomialCardCondition_2 a A) (hB : MvPolynomialCardCondition_2 b B) :
    MvPolynomialCardCondition_2 (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem matrixAddApply_4 {a : ℝ} {A B : FlipCondition m ℚ_[l]} (hA : MvPolynomialCardCondition_2 a A) (hB : MvPolynomialCardCondition_2 a B) : MvPolynomialCardCondition_2 a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem sumMembership_89 {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → FlipCondition m ℚ_[l])
    (h : ∀ i ∈ s, MvPolynomialCardCondition_2 a (f i)) : MvPolynomialCardCondition_2 a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem matrixDiagonalNatCast (c : ℕ) : MvPolynomialCardCondition_2 1 ((c : FlipCondition m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem succPowSucc_28 {A : FlipCondition m ℚ_[l]} (hA : MvPolynomialCardCondition_2 1 A) (k : ℕ) : MvPolynomialCardCondition_2 1 (A ^ k) := by
  induction k with
  | zero => simpa using matrixDiagonalNatCast (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using matrixMulApply_17 zero_le_one zero_le_one ih hA

theorem subEqAddNegNegRight {ε δ : FlipCondition m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : MvPolynomialCardCondition_2 E ε) (hLe_73 : ε * ε = ε)
    (hδ : MvPolynomialCardCondition_2 1 δ) (hc : Commute ε δ) (N : ℕ) : MvPolynomialCardCondition_2 E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply sumMembership_89 _ (by linarith)
  intro k _
  have h1 : MvPolynomialCardCondition_2 1 ((-δ) ^ (N - k)) := succPowSucc_28 (fun i j => by simpa using hδ i j) _
  have h2 : MvPolynomialCardCondition_2 1 ((N.choose k : FlipCondition m ℚ_[l])) := matrixDiagonalNatCast _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((matrixMulApply_17 zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq hLe_73 hk.ne']
    have := matrixMulApply_17 (by linarith) zero_le_one (matrixMulApply_17 (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem normLeOneInProof_22 (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hAlgebraMapNeZero : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with ratFunc_83
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have hl1Impl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, ratFunc_83]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem powEqZ_6 (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have hExpIdentity_7 : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' hExpIdentity_7
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem canonicalHeightsIdentity_18 (A B : FlipCondition m ℚ) : (canonicalHeights_3 (A * B) : FlipCondition m ℚ_[l]) = canonicalHeights_3 A * canonicalHeights_3 B := by
  ext i j
  simp [canonicalHeights_3, Matrix.mul_apply]

theorem canonicalHeightsIdentity_11 (A B : FlipCondition m ℚ) : (canonicalHeights_3 (A + B) : FlipCondition m ℚ_[l]) = canonicalHeights_3 A + canonicalHeights_3 B := by
  ext i j
  simp [canonicalHeights_3]

theorem canonicalHeightsIdentity_20 (q : ℚ) (A : FlipCondition m ℚ) : (canonicalHeights_3 (q • A) : FlipCondition m ℚ_[l]) = (q : ℚ_[l]) • canonicalHeights_3 A := by
  ext i j
  simp [canonicalHeights_3]

theorem canonicalHeightsIdentity_13 (A : FlipCondition m ℚ) (N : ℕ) : (canonicalHeights_3 (A ^ N) : FlipCondition m ℚ_[l]) = canonicalHeights_3 A ^ N := by
  induction N with
  | zero => ext i j; simp [canonicalHeights_3, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, canonicalHeightsIdentity_18, ih, pow_succ]

theorem canonicalHeightsIdentity_17 {ι : Type} (s : Finset ι) (f : ι → FlipCondition m ℚ) :
    (canonicalHeights_3 (∑ i ∈ s, f i) : FlipCondition m ℚ_[l]) = ∑ i ∈ s, canonicalHeights_3 (f i) := by
  ext i j
  simp [canonicalHeights_3, Matrix.sum_apply]

theorem canonicalHeights_51 (A : FlipCondition m ℤ) : MvPolynomialCardCondition_2 1 (canonicalHeights_3 (isAlgebraicIff A) : FlipCondition m ℚ_[l]) := by
  intro i j
  simpa [canonicalHeights_3, isAlgebraicIff] using Padic.norm_int_le_one (p := l) (A i j)

end apprInProof

theorem eqZeroOrPosHaveI : NumberFieldPrimeCondition_18 := by
  intro F _ _ m ω l _ ε hO hε hidImpl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hAlgebraMapNeZero : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hl1Impl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have extInProof_4 : ∀ a ∈ canonicalHeights_3 (l := l) '' Set.range ω, ∀ b ∈ canonicalHeights_3 (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← canonicalHeightsIdentity_18, ← canonicalHeightsIdentity_18, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (canonicalHeights_3 (l := l) '' Set.range ω), ∀ q ∈ canonicalHeights_3 (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact extInProof_4 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (canonicalHeights_3 (ω y) : FlipCondition m ℚ_[l]) = (g i : FlipCondition m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d hd0Impl hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have hCanonicalHeightsIdentity_5 : ∀ (z : ℤ) (A : FlipCondition m ℚ), (canonicalHeights_3 ((z : FlipCondition m ℚ) * A) : FlipCondition m ℚ_[l]) = (z : ℚ_[l]) • canonicalHeights_3 A := by
    intro z A
    rw [show ((z : FlipCondition m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [canonicalHeights_3, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hCanonicalHeightsIdentity_3 : ∀ (z : ℕ) (A : FlipCondition m ℚ), (canonicalHeights_3 ((z : FlipCondition m ℚ) * A) : FlipCondition m ℚ_[l]) = (z : ℚ_[l]) • canonicalHeights_3 A := by
    intro z A
    rw [show ((z : FlipCondition m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [canonicalHeights_3, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (canonicalHeights_3 (ω (b i)) : FlipCondition m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (canonicalHeights_3 (ω ((b i : 𝓞 F) : F)) : FlipCondition m ℚ_[l]) = (d i : ℚ_[l]) • (g i : FlipCondition m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, hCanonicalHeightsIdentity_5, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast hd0Impl i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s mulIdentity_8 using fun i => normLeOneInProof_22 (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have hOutDistinct : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) hl1Impl
  have hKerSubschemeIsoIdentity : MvPolynomialCardCondition_2 ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ hl1Impl.le
  let Q : FlipCondition m ℚ_[l] := canonicalHeights_3 (ω x)
  have hSpanIdentity_3 : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (canonicalHeights_3 (ω (b i)) : FlipCondition m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, canonicalHeightsIdentity_17]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hCoeffEqBy_2 : ω ((q i : ℚ) : F) = algebraMap ℚ (FlipCondition m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, hCoeffEqBy_2, ← Algebra.smul_def, canonicalHeightsIdentity_20]
  let δ := ε - Q
  have hCanonicalHeightsIdentity_4 : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (canonicalHeights_3 (ω (b i)) : FlipCondition m ℚ_[l]) := by
    simp only [δ]
    rw [hε', hSpanIdentity_3, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hLeTransIdentity_47 : MvPolynomialCardCondition_2 1 δ := by
    rw [hCanonicalHeightsIdentity_4]
    apply sumMembership_89 _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := canonicalHeights_51 (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (mulIdentity_8 i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have mulEqZero_2 : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right mulEqZero_2
  have polynomialCondition_12 : ∀ N : ℕ, MvPolynomialCardCondition_2 ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have hNatDegreeLeN_2 : Q = ε - δ := by simp only [δ]; abel
    rw [hNatDegreeLeN_2]
    exact subEqAddNegNegRight he1 hKerSubschemeIsoIdentity hidImpl hLeTransIdentity_47 hεδ N
  have hNormLeX : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (isAlgebraicIff A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ hAlgebraMapNeZero)]
      have h3 : (isAlgebraicIff A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := polynomialCondition_12 N i j
    simp only [Q] at h4
    rw [← canonicalHeightsIdentity_13] at h4
    have h5 : (canonicalHeights_3 ((ω x) ^ N) : FlipCondition m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := powEqZ_6 (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : FlipCondition m ℤ →ₗ[ℤ] FlipCondition m ℚ :=
    (AddMonoidHom.mk' (fun B : FlipCondition m ℤ => ((l : ℚ) ^ e)⁻¹ • isAlgebraicIff B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [isAlgebraicIff])).toIntLinearMap
  have hpowImpl : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using hNormLeX N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have hle0 : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ hAlgebraMapNeZero
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (FlipCondition m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact hpowImpl N
  have hIsIntegralIdentity_25 : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have isIntegralInProof_186 : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp hIsIntegralIdentity_25
  obtain ⟨A, hA⟩ := hO ⟨x, isIntegralInProof_186⟩
  have hA' : ω x = isAlgebraicIff A := hA
  have hAbelIdentity_12 : ε = Q + δ := by simp only [δ]; abel
  rw [hAbelIdentity_12]
  have hOneLeMul_3 : Q = canonicalHeights_3 (isAlgebraicIff A) := by simp only [Q]; rw [hA']
  rw [hOneLeMul_3]
  exact matrixAddApply_4 (canonicalHeights_51 A) hLeTransIdentity_47

end PureShimura.E7
