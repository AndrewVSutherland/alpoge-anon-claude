module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open MvPolynomial
open Fintype (card)
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff)

namespace BotEquivDefIsFractionRingDenTheory


theorem homogeneousComponentIdentity {σ : Type} {c f : MvPolynomial σ ℚ} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hmn : m ≤ n) :
    homogeneousComponent n (c * f) = homogeneousComponent (n - m) c * f := by
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have key : ∀ e, homogeneousComponent n (homogeneousComponent e c * f) =
      if e = n - m then homogeneousComponent e c * f else 0 := by
    intro e
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous e c).mul hf)]
    by_cases he : e = n - m
    · simp [he, Nat.sub_add_cancel hmn]
    · have hNeInProof : n ≠ e + m := by omega
      simp [he, hNeInProof]
  simp_rw [key]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

theorem powMemSubmodule_5 {ι κ : Type} [Fintype ι] (f : κ → MvPolynomial ι ℚ)
    (h : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ N, (X i : MvPolynomial ι ℚ) ^ N ∈ Ideal.span (Set.range f) := by
  have hmem : (X i : MvPolynomial ι ℚ) ∈
      vanishingIdeal ℚ (zeroLocus (AlgebraicClosure ℚ) (Ideal.span (Set.range f))) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have : x = 0 := h x fun k => hx (f k) (Ideal.subset_span ⟨k, rfl⟩)
    simp [this]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  exact hmem

theorem mvPolynomialEqSum_17 {ι κ : Type} [Fintype κ] {m N : ℕ} (f : κ → MvPolynomial ι ℚ)
    (hf : ∀ k, (f k).IsHomogeneous m) (hmN : m ≤ N) (p : MvPolynomial ι ℚ) (hp : p.IsHomogeneous N)
    (h : p ∈ Ideal.span (Set.range f)) :
    ∃ b : κ → MvPolynomial ι ℚ, (∀ k, (b k).IsHomogeneous (N - m)) ∧ p = ∑ k, b k * f k := by
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h
  refine ⟨fun k => homogeneousComponent (N - m) (c k), fun k => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hN : homogeneousComponent N p = p := by
    simpa using homogeneousComponent_of_mem (m := N) ((mem_homogeneousSubmodule N p).mpr hp)
  rw [← hN, ← hc, map_sum]
  exact Finset.sum_congr rfl fun k _ => homogeneousComponentIdentity (hf k) hmN

theorem nMembership_19 {ι K : Type} [Field K] [Algebra ℚ K] {L : IntermediateField ℚ K}
    {S : Subalgebra L K} (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (N : Submodule S K) (p : MvPolynomial ι ℚ)
    (hp : ∀ μ ∈ p.support, φ (monomial μ 1) ∈ N) : φ p ∈ N := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hq : algebraMap ℚ K (p.coeff μ) ∈ S := S.algebraMap_mem (⟨_, L.algebraMap_mem (p.coeff μ)⟩ : L)
  have : φ (monomial μ (p.coeff μ)) = (⟨_, hq⟩ : S) • φ (monomial μ 1) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    show _ = algebraMap ℚ K (p.coeff μ) * _
    rw [← AlgHom.commutes φ, ← map_mul, algebraMap_eq, C_mul_monomial, mul_one]
  rw [this]
  exact N.smul_mem _ (hp μ hμ)

theorem isIntegralGt_3 {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} (hm : 1 ≤ m)
    (f : κ → MvPolynomial ι ℚ) (hf : ∀ k, (f k).IsHomogeneous m)
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0)
    {K : Type} [Field K] [Algebra ℚ K] (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (L : IntermediateField ℚ K) (i : ι) :
    IsIntegral (Algebra.adjoin L (Set.range fun k => φ (f k))) (φ (X i)) := by
  set S := Algebra.adjoin L (Set.range fun k => φ (f k))
  choose mvPolynomialCard_15 algebraicNumbersInr using powMemSubmodule_5 f hz
  set inlInr_2 := m + ∑ j, mvPolynomialCard_15 j
  have hpowImpl : ∀ j, (X j : MvPolynomial ι ℚ) ^ inlInr_2 ∈ Ideal.span (Set.range f) := fun j => by
    have hle : mvPolynomialCard_15 j ≤ inlInr_2 := le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact Ideal.mul_mem_left _ _ (algebraicNumbersInr j)
  choose b hb hPowEqLtTwoPowSelf using fun j => mvPolynomialEqSum_17 f hf (Nat.le_add_right m _) _
    (isHomogeneous_X_pow j inlInr_2) (hpowImpl j)
  let gen : (ι → Fin inlInr_2) → K := fun e => φ (monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) 1)
  set N : Submodule S K := Submodule.span S (Set.range gen)
  have hfSImpl : ∀ k, φ (f k) ∈ S := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  have hmono : ∀ d (μ : ι →₀ ℕ), μ.degree = d → φ (monomial μ 1) ∈ N := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro μ hμ
      by_cases finsuppSingle_53 : ∀ j, μ j < inlInr_2
      · refine Submodule.subset_span ⟨fun j => ⟨μ j, finsuppSingle_53 j⟩, ?_⟩
        simp only [gen]
        congr 3
        ext j
        simp
      push Not at finsuppSingle_53
      obtain ⟨j, hj⟩ := finsuppSingle_53
      set μ' := μ - Finsupp.single j inlInr_2
      have hμ' : μ' + Finsupp.single j inlInr_2 = μ := by
        ext l
        by_cases hl : l = j
        · subst hl; simp [μ', hj]
        · simp [μ', Ne.symm hl]
      have hdegImpl : μ'.degree + inlInr_2 = d := by
        have := congrArg Finsupp.degree hμ'
        rw [map_add, Finsupp.degree_single] at this
        omega
      have heq : φ (monomial μ 1) = ∑ k, φ (f k) * φ (b j k * monomial μ' 1) := by
        rw [← hμ', monomial_add_single, mul_comm, hPowEqLtTwoPowSelf j, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← map_mul]
        ring_nf
      rw [heq]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hinImpl : φ (b j k * monomial μ' 1) ∈ N := by
        have hhom : (b j k * monomial μ' 1).IsHomogeneous (inlInr_2 - m + μ'.degree) :=
          (hb j k).mul (isHomogeneous_monomial _ rfl)
        refine nMembership_19 φ N _ fun ν hν => ih (inlInr_2 - m + μ'.degree) ?_ ν ?_
        · omega
        · have := hhom (mem_support_iff.mp hν)
          have e : ν.degree = Finsupp.weight 1 ν := by rw [Finsupp.degree_eq_weight_one]; rfl
          rw [e]
          exact this
      have : φ (f k) * φ (b j k * monomial μ' 1) = (⟨_, hfSImpl k⟩ : S) • φ (b j k * monomial μ' 1) := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]
      exact N.smul_mem _ hinImpl
  have hallImpl : ∀ p : MvPolynomial ι ℚ, φ p ∈ N := fun p =>
    nMembership_19 φ N p fun μ _ => hmono _ μ rfl
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) _ ?_
  · intro hbot
    have h1 := hallImpl 1
    rw [hbot, map_one, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      rw [smul_eq_mul, ← map_mul]
      exact hallImpl _
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx


theorem denLePow {e : ℕ} (u : Polynomial ℤ) (hu : u ≠ 0)
    (hs : ∑ n ∈ u.support, (u.coeff n).natAbs ≤ 2 ^ e) (q : ℚ) (hq : Polynomial.aeval q u = 0) :
    q.den ≤ 2 ^ e ∧ |q| ≤ 2 ^ e := by
  have hl : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu
  set d := u.natDegree with hd
  have hsum : ∑ n ∈ Finset.range (d + 1), (u.coeff n).natAbs ≤ 2 ^ e := by
    rwa [← Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ (p := u))
      fun n _ hn => by simp [Polynomial.notMem_support_iff.mp hn]]
  rw [Finset.sum_range_succ] at hsum
  have hL : 1 ≤ (u.coeff d).natAbs := Int.natAbs_pos.mpr hl
  refine ⟨?_, ?_⟩
  · have h1 := Int.natAbs_dvd_natAbs.mpr (den_dvd_of_is_root (A := ℤ) (K := ℚ) hq)
    rw [Rat.isFractionRingDen] at h1
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) h1).trans (by rw [Polynomial.leadingCoeff, ← hd]; omega)
  by_cases hq1Impl : |q| ≤ 1
  · exact hq1Impl.trans (one_le_pow₀ (by norm_num))
  replace hq1Impl := not_le.mp hq1Impl
  have hd0Impl : 0 < d := by
    by_contra h0
    have h0Impl : u.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0Impl, Polynomial.aeval_C] at hq
    apply hl
    simp only [Polynomial.leadingCoeff, h0Impl]
    simpa using hq
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hd] at hq
  set S : ℕ := ∑ n ∈ Finset.range d, (u.coeff n).natAbs
  have hq0Impl : (0 : ℚ) < |q| := by linarith
  have key : |q| ^ d ≤ (S : ℚ) * |q| ^ (d - 1) := by
    calc |q| ^ d ≤ ((u.coeff d).natAbs : ℚ) * |q| ^ d := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hL)
      _ = |u.coeff d • q ^ d| := by rw [zsmul_eq_mul, abs_mul, abs_pow]; simp
      _ = |∑ n ∈ Finset.range d, u.coeff n • q ^ n| := by rw [eq_neg_of_add_eq_zero_right hq, abs_neg]
      _ ≤ ∑ n ∈ Finset.range d, |u.coeff n • q ^ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range d, ((u.coeff n).natAbs : ℚ) * |q| ^ (d - 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [zsmul_eq_mul, abs_mul, abs_pow]
          refine mul_le_mul (by simp) (pow_le_pow_right₀ hq1Impl.le (by simp at hn; omega)) (by positivity) (by positivity)
      _ = (S : ℚ) * |q| ^ (d - 1) := by rw [← Finset.sum_mul]; push_cast [S]; rfl
  have hqS : |q| ≤ S := by
    have : |q| ^ d = |q| * |q| ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this] at key
    exact le_of_mul_le_mul_right key (by positivity)
  exact hqS.trans (by exact_mod_cast (show S ≤ 2 ^ e by omega))

theorem aevalEqOptionEquivLeft_12 {τ K : Type} [CommRing K] (x : K) (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim x y) H = (optionEquivLeft ℤ τ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact (map_intCast (Polynomial.eval₂RingHom (aeval (R := ℤ) y).toRingHom x) a).symm
  | add p r hp hr => simp [hp, hr]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem denLeNum_2 {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {e : ℕ}
    (q : ℚ) (h : AlgOfSize e y (algebraMap ℚ K q)) : q.den ≤ 2 ^ e ∧ q.num.natAbs ≤ 2 ^ (2 * e) := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := h
  obtain ⟨P, hPdef⟩ : ∃ P, P = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hPc : ∀ n b, (P.coeff n).coeff b = H.coeff (Finsupp.optionElim n b) := by
    intro n b; rw [hPdef, optionEquivLeft_coeff_coeff]
  have hP : P ≠ 0 := hPdef ▸ (map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).mpr hH0
  obtain ⟨n0, hn0Impl⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra hc
    exact hP (Polynomial.ext fun n => by simpa using not_exists.mp hc n)
  obtain ⟨β, hβ⟩ : ∃ β, (P.coeff n0).coeff β ≠ 0 := by
    by_contra hc
    exact hn0Impl (MvPolynomial.ext _ _ fun b => by simpa using not_exists.mp hc b)
  obtain ⟨u, hu⟩ : ∃ u : Polynomial ℤ, u = ∑ n ∈ P.support, Polynomial.monomial n ((P.coeff n).coeff β) :=
    ⟨_, rfl⟩
  have hcu : ∀ n, u.coeff n = H.coeff (Finsupp.optionElim n β) := by
    intro n
    rw [← hPc, hu, Polynomial.finsetSum_coeff]
    by_cases hn : P.coeff n = 0
    · simp [Polynomial.coeff_monomial, hn]
    · simp [Polynomial.coeff_monomial, hn]
  have hu0 : u ≠ 0 := fun h0 => hβ (by rw [hPc, ← hcu, h0, Polynomial.coeff_zero])
  have hs : ∑ n ∈ u.support, (u.coeff n).natAbs ≤ 2 ^ e := by
    calc ∑ n ∈ u.support, (u.coeff n).natAbs
        = ∑ s ∈ u.support.image (fun n => Finsupp.optionElim n β), (H.coeff s).natAbs := by
          rw [Finset.sum_image]
          · simp [hcu]
          · intro a _ b _ hab
            simpa using congrArg (· none) hab
      _ ≤ ∑ s ∈ H.support, (H.coeff s).natAbs := Finset.sum_le_sum_of_subset (by
          intro s hs
          simp only [Finset.mem_image, Polynomial.mem_support_iff] at hs
          obtain ⟨n, hn, rfl⟩ := hs
          rw [hcu] at hn
          exact mem_support_iff.mpr hn)
      _ ≤ 2 ^ e := boundedDegree_138.2
  have oneLeExpExp : Polynomial.aeval q u = 0 := by
    have hQ : aeval y (∑ n ∈ P.support, C (q ^ n) * map (algebraMap ℤ ℚ) (P.coeff n)) = 0 := by
      rw [← hHt, aevalEqOptionEquivLeft_12, ← hPdef, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, aeval_C, aeval_map_algebraMap, map_pow, mul_comm]
      rfl
    have h0 := congrArg (fun p : MvPolynomial τ ℚ => p.coeff β) (hy.eq_zero_of_aeval_eq_zero _ hQ)
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h0
    rw [hu, map_sum]
    simpa [Polynomial.aeval_monomial, mul_comm] using h0
  obtain ⟨hden, habs⟩ := denLePow u hu0 hs q oneLeExpExp
  refine ⟨hden, ?_⟩
  have h1 : (q.num.natAbs : ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have h2 : (q.num.natAbs : ℚ) ≤ 2 ^ (2 * e) := by
    rw [h1, two_mul, pow_add]
    exact mul_le_mul habs (by exact_mod_cast hden) (by positivity) (by positivity)
  exact_mod_cast h2

theorem algOfSizeAeval {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (P : MvPolynomial τ ℤ)
    (hP : Bounded g P) (hP0 : constantCoeff P = 0) : AlgOfSize (g + 1) y (aeval y P) := by
  classical
  refine ⟨X none - rename some P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (aeval fun o : Option τ => o.elim (1 : K) fun _ => 0) h0
    simp only [map_sub, aeval_X, aeval_rename, map_zero] at this
    have h1 : aeval ((fun o : Option τ => o.elim (1 : K) fun _ => 0) ∘ some) P = 0 := by
      have : ((fun o : Option τ => o.elim (1 : K) fun _ => 0) ∘ some) = fun _ => 0 := rfl
      rw [this, aeval_zero', hP0, map_zero]
    simp [h1] at this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · have h := Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound_3 (X none : MvPolynomial (Option τ) ℤ) (-(rename some P))
    rw [← sub_eq_add_neg, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffIdentity] at h
    have hX : supportCoeff (X none : MvPolynomial (Option τ) ℤ) = 1 := by
      rw [X, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]; rfl
    have hr : supportCoeff (rename some P) = supportCoeff P := by
      unfold supportCoeff
      rw [support_rename_of_injective (Option.some_injective _), Finset.sum_image]
      · exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ (Option.some_injective _)]
      · intro a _ b _ hab; exact Finsupp.mapDomain_injective (Option.some_injective _) hab
    have hP2 : supportCoeff P ≤ 2 ^ g := hP.2
    change supportCoeff _ ≤ _
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [pow_succ]; omega
  · simp [aeval_rename, Function.comp_def]

theorem monicEqZero_20 (G : ℕ → ℕ) (hI : SizeCalculus.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : Type} [Field K] [CharZero K] (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (hφ : Function.Injective φ)
    (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ ≤ g) (hm : 1 ≤ m)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k))
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ W : Polynomial (MvPolynomial κ ℚ), W.Monic ∧ W.natDegree ≤ G (g + 1) ∧
      (∀ j, (W.coeff j).totalDegree ≤ G (g + 1) ∧ ∀ a, ((W.coeff j).coeff a).den ≤ 2 ^ G (g + 1) ∧
        ((W.coeff j).coeff a).num.natAbs ≤ 2 ^ (2 * G (g + 1))) ∧
      Polynomial.eval₂ (aeval fun k => map (algebraMap ℤ ℚ) (f k)).toRingHom (X i) W = 0 := by
  classical
  set mvPolynomialEval_2 : κ → MvPolynomial ι ℚ := fun k => map (algebraMap ℤ ℚ) (f k) with hfQImpl
  have hind : AlgebraicIndependent ℚ fun j => φ (X j) :=
    (MvPolynomial.algebraicIndependent_X ι ℚ).map' hφ
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := ι, y := fun j => φ (X j), indep := hind }
  let c : Empty → K := Empty.elim
  let z : κ → K := fun k => φ (mvPolynomialEval_2 k)
  have hφa : ∀ P : MvPolynomial ι ℤ, aeval E.y P = φ (map (algebraMap ℤ ℚ) P) := by
    intro P
    have h : (aeval E.y).toRingHom = φ.toRingHom.comp (map (algebraMap ℤ ℚ)) :=
      MvPolynomial.ringHom_ext (fun n => by simp) (fun j => by simp [E])
    exact congrArg (fun F : MvPolynomial ι ℤ →+* K => F P) h
  have hg1 : 1 ≤ g := by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega
  have hFc : E.FamImpl (g + 1) c := ⟨by change card ι ≤ g + 1; omega, by simp, fun l => l.elim⟩
  have hFMemDep : E.FamImpl (g + 1) z := by
    refine ⟨by change card ι ≤ g + 1; omega, by omega, fun k => ?_⟩
    have h := algOfSizeAeval E.y (f k) (hf k).2 ?_
    · rwa [hφa] at h
    · have := (hf k).1.coeff_eq_zero (d := 0) (by simp; omega)
      simpa [constantCoeff] using this
  have hx : AlgOfSize (g + 1) E.y (E.y i) := by
    have h := algOfSizeAeval (g := g) E.y (X i : MvPolynomial ι ℤ) ⟨by rw [totalDegree_X]; omega, ?_⟩ (by simp)
    · rwa [aeval_X] at h
    · have : supportCoeff (X i : MvPolynomial ι ℤ) = 1 := by rw [X, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]; rfl
      change supportCoeff _ ≤ _
      rw [this]; exact Nat.one_le_two_pow
  have hzQ : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (mvPolynomialEval_2 k) = 0) → x = 0 := fun x hx =>
    hz x fun k => by have := hx k; rwa [MvPolynomial.aeval_map_algebraMap] at this
  have hint := isIntegralGt_3 hm mvPolynomialEval_2 (fun k => (hf k).1.map _) hzQ φ (gen c) i
  obtain ⟨W, hmonImpl, hdegImpl, hcoImpl, logHeightLeFinrank⟩ := hI E (g + 1) Empty κ c z (E.y i) hFc hFMemDep hx hint
  have hbot : gen c = ⊥ := by
    simp [gen, c, Set.range_eq_empty]
  let ψ : gen c →+* ℚ :=
    (IntermediateField.botEquiv ℚ K).toRingHom.comp (IntermediateField.equivOfEq hbot).toRingHom
  have hψ : ∀ t : gen c, algebraMap ℚ K (ψ t) = t := by
    intro t
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (IntermediateField.equivOfEq hbot t).2
    have hu : IntermediateField.equivOfEq hbot t = algebraMap ℚ (⊥ : IntermediateField ℚ K) q :=
      Subtype.ext hq.symm
    change algebraMap ℚ K (IntermediateField.botEquiv ℚ K (IntermediateField.equivOfEq hbot t)) = t
    rw [hu, IntermediateField.botEquiv_def]
    exact hq.trans rfl
  have hcomp : ((φ : MvPolynomial ι ℚ →+* K).comp (aeval mvPolynomialEval_2).toRingHom).comp (MvPolynomial.map ψ) =
      (aeval z).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun t => ?_) (fun k => ?_)
    · simp [hψ]
    · simp [z]
  refine ⟨W.map (MvPolynomial.map ψ), hmonImpl.map _, Polynomial.natDegree_map_le.trans hdegImpl, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    refine ⟨(Finset.sup_mono (support_map_subset ψ _)).trans (hcoImpl j).1, fun a => ?_⟩
    rw [coeff_map]
    exact denLeNum_2 hind _ (by rw [hψ]; exact (hcoImpl j).2 a)
  · apply hφ
    rw [map_zero, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp]
    exact logHeightLeFinrank

theorem monicEqZero (G : ℕ → ℕ) (hI : SizeCalculus.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ ≤ g) (hm : 1 ≤ m)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k))
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ W : Polynomial (MvPolynomial κ ℚ), W.Monic ∧ W.natDegree ≤ G (g + 1) ∧
      (∀ j, (W.coeff j).totalDegree ≤ G (g + 1) ∧ ∀ a, ((W.coeff j).coeff a).den ≤ 2 ^ G (g + 1) ∧
        ((W.coeff j).coeff a).num.natAbs ≤ 2 ^ (2 * G (g + 1))) ∧
      Polynomial.eval₂ (aeval fun k => map (algebraMap ℤ ℚ) (f k)).toRingHom (X i) W = 0 := by
  let K := FractionRing (MvPolynomial ι ℚ)
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  exact monicEqZero_20 G hI (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
    (IsFractionRing.injective (MvPolynomial ι ℚ) K) f hcard hm hf hz i

end BotEquivDefIsFractionRingDenTheory
end Arithmetic.V.EffectiveForm.HeightBounds
