module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.VojtaSharpForm.TangentSpaceHeights.InfiniteOfInjective
public import P.VojtaSharpForm.TangentSpaceHeights.PushNot
public import P.VojtaSharpForm.TangentSpaceHeights.StepHiter
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.VojtaSharpForm.TangentSpaceHeights.ExpBound

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition NatDegreeCoeffCondition supportCoeff)
open Fintype (card)

namespace DualConditionLiftConditionCondition_2
open NumIntCastDenIntCastTheory

variable {K μ : Type} [Field K] [CharZero K]

def natDegreeIdentity {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m

def mvPolynomialInProof_55 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m

omit [CharZero K] in
theorem aevalIdentity_813 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (mvPolynomialInProof_55 A i) = natDegreeIdentity A y i := by
  simp [mvPolynomialInProof_55, natDegreeIdentity, map_sum]

theorem isIntegralAdjoin_19 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)

theorem mvPolynomialNeAeval_3 [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (natDegreeIdentity A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (natDegreeIdentity A y j) fun i => natDegreeIdentity A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (natDegreeIdentity A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDegreeIdentity A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDegreeIdentity A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (natDegreeIdentity A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDegreeIdentity A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine Arithmetic.V.EffectiveForm.SizeCalculus.MonotoneFamCondition.isIntegralInProof_3 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [natDegreeIdentity]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have hpowImpl : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (natDegreeIdentity A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (hpowImpl _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, hdInProof, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (hpowImpl _ hn)) hind
    obtain ⟨c, hComputableGt, hc⟩ := Arithmetic.V.EffectiveForm.SizeCalculus.infiniteOfInjective_3 Arithmetic.V.EffectiveForm.SizeCalculus.pushNotInProof_23 ℚ K
      {i // i ≠ j} (natDegreeIdentity A y j) (fun i => natDegreeIdentity A y i) P D hP0 hdInProof hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have hform : ∀ k, natDegreeIdentity A' y k = natDegreeIdentity A y (e k) - (c (e k) : K) * natDegreeIdentity A y j := by
      intro k
      simp only [natDegreeIdentity, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast hComputableGt _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          add_le_add h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have hsetImpl : Set.range (natDegreeIdentity A' y) =
          Set.range fun i : {i // i ≠ j} => natDegreeIdentity A y i - (c i : K) * natDegreeIdentity A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (hform k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [hform]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (natDegreeIdentity A' y))) (natDegreeIdentity A y j) := by
        rw [hsetImpl]
        exact hc
      have hallImpl : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (natDegreeIdentity A' y))) (natDegreeIdentity A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : natDegreeIdentity A y i = natDegreeIdentity A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * natDegreeIdentity A y j := by
            rw [hform]
            simp
          rw [hi]
          refine (Arithmetic.V.EffectiveForm.SizeCalculus.MonotoneFamCondition.isIntegralInProof_3
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact Arithmetic.V.EffectiveForm.SizeCalculus.MonotoneFamCondition.isIntegralInProof_3 (natCast_mem _ _)
      exact Arithmetic.V.EffectiveForm.SizeCalculus.MonotoneFamCondition.isIntegralInProof_5
        (fun x hx => isIntegralAdjoin_19 hallImpl hx) (hint m)

theorem jNotMemAlgebraicIndependent {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra htrImpl
  have hopt := (hS.option_iff_transcendental (w j)).2 htrImpl
  have hinImpl : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((hinImpl i h).trans (hinImpl i' h').symm)
  have hinsImpl : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert hopt.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [hinImpl i h]
  have := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem sizedInProof {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : SizedImpl X L y f) : SizedImpl X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)

theorem mvPolynomialLeTotalDegree {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem mvPolynomialInProof_708 [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : MatrixDerivationCondition X b (mvPolynomialInProof_55 A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound _ _) (le_trans ?_ hM)
    calc ∑ m, supportCoeff (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffLeNatAbs]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp

theorem sizedDim_3 (hS : CharZeroIsTranscendenceBasis) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, SizedImpl X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : SizedImpl X (L + dimInProof a 1) T (natDegreeIdentity A y i) := by
  have coeffFinsupp_4 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aevalIdentity_813]
  exact (hS a X L s K μ T y hT hs hALeL hX coeffFinsupp_4 hy).1 _ (mvPolynomialInProof_708 A hL hA hM i)

theorem pNeTotalDegree_4 (hS : CharZeroIsTranscendenceBasis) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, SizedImpl X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (hDepPos_3 : ¬ AlgebraicIndependent ℚ (natDegreeIdentity A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + dimInProof a 1 + dimInProof a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (natDegreeIdentity A y j) fun i => natDegreeIdentity A y i) P = 0 := by
  classical
  obtain ⟨j, S, hjSImpl, hind, halg⟩ := jNotMemAlgebraicIndependent (natDegreeIdentity A y) hDepPos_3
  have hw : ∀ i, SizedImpl X (L + dimInProof a 1) T (natDegreeIdentity A y i) := sizedDim_3 hS T y A M hT hs hALeL hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + dimInProof a 1) s K S T (fun i : S => natDegreeIdentity A y i) hT hs
    (hALeL.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (natDegreeIdentity A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => hjSImpl (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((mvPolynomialLeTotalDegree _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (natDegreeIdentity A y j) fun i => natDegreeIdentity A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (natDegreeIdentity A y j) fun i => natDegreeIdentity A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe

omit [CharZero K] in
theorem optionEquivLeftEqAeval_4 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key

theorem optionEquivLeftIdentity_4 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key

theorem finsuppEqSum_19 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

theorem optionEquivLeftBound {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : MatrixDerivationCondition X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, MatrixDerivationCondition X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have hdegImpl : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (finsuppEqSum_19 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra hNeInProof
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
    have := hdegImpl k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := hdegImpl k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold supportCoeff
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd

theorem optionEquivLeftEqZero_3 {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, hpmImpl, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) hpmImpl
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have oneLeExpExp : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, optionEquivLeftEqAeval_4, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint oneLeExpExp)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← optionEquivLeftEqAeval_4, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]

end DualConditionLiftConditionCondition_2

open DualConditionLiftConditionCondition_2 NumIntCastDenIntCastTheory in
theorem dimSize : DualConditionLiftConditionCondition_2 := by
  intro optionEquivLeftInProof_8 hFH hS a X L s K μ _ _ _ T y b hT hs hALeL hX hμ hy hb hint
  classical
  set L₀ := L + dimInProof a 2 with hnGe
  set D := size (L₀ + dimInProof a 1 + dimInProof a 1) with hD
  have hLeTransIdentity_146 : a ≤ L₀ := le_trans hALeL (Nat.le_add_right _ _)
  have hy₀ : ∀ m, SizedImpl X L₀ T (y m) := fun m => sizedInProof hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := sizeBound_19 hX hμ
  obtain ⟨r, A, hr, hA, hind, hIsIntegralIdentity_2⟩ := mvPolynomialNeAeval_3 y D (fun ι _ A hι hA hDepPos_3 =>
    pNeTotalDegree_4 hS T y ((D + 1) ^ card μ) hT hs hLeTransIdentity_146 hX hμ hy₀ hM ι A hι hA hDepPos_3)
  set z := natDegreeIdentity A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    Arithmetic.V.EffectiveForm.SizeCalculus.MonotoneFamCondition.isIntegralInProof_5 (fun x hx => isIntegralAdjoin_19 hIsIntegralIdentity_2 hx) hint
  have hzs : ∀ i, SizedImpl X (L₀ + dimInProof a 1) T (z i) := fun i => sizedDim_3 hS T y A _ hT hs hLeTransIdentity_146 hX hμ hy₀ hA hM i
  have hDotProductIdentity : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨MatrixRootCondition, hSqNorm, hDimLeAddRight, hPz⟩ := (hS a X (L₀ + dimInProof a 1) s K (Fin r) T z hT hs (hLeTransIdentity_146.trans (Nat.le_add_right _ _))
    hX hDotProductIdentity hzs).2 b (sizedInProof hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set MvPolynomialCarrier_3 := MvPolynomial.map (Int.castRingHom ℚ) MatrixRootCondition with mvPolynomialCastRingHom_7
  have hInjectiveIdentity_53 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have hMapZeroDistinct_10 : MvPolynomialCarrier_3 ≠ 0 := fun h => hSqNorm (hInjectiveIdentity_53 _ (by rw [← mvPolynomialCastRingHom_7, h, map_zero]))
  have realInProof_31 : aeval (fun o : Option (Fin r) => o.elim b z) MvPolynomialCarrier_3 = 0 := by
    rw [mvPolynomialCastRingHom_7, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, hWP, maximalIdealValuation_2, hW⟩ := optionEquivLeftEqZero_3 z b hind hbz MvPolynomialCarrier_3 realInProof_31
  have hW1Impl : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, maximalIdealValuation_2.coeff_natDegree]
    simp
  have hTotalDegreeEqSupMono : MvPolynomialCarrier_3.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hDimLeAddRight.1
  have hNatDegreeIdentity : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := hWP
    have hPolynomialGtAlgebraMap : W ≠ 0 := by rintro rfl; exact hMapZeroDistinct_10 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact hMapZeroDistinct_10 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain hPolynomialGtAlgebraMap hV0
    rw [← hV] at this
    omega
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hAbcStatementEqBy_6 : ∀ α, AbcStatement.ht (MvPolynomialCarrier_3.coeff α) ≤ D * Real.log X := by
    intro α
    rw [mvPolynomialCastRingHom_7, MvPolynomial.coeff_map, eq_intCast]
    have hle : (MatrixRootCondition.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ hDimLeAddRight.2
      by_cases hα : α ∈ MatrixRootCondition.support
      · exact Finset.single_le_sum (f := fun β => (MatrixRootCondition.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (abcStatementLeLog _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have hLogIdentity_70 := hFH a D ℚ (Option (Fin r)) MvPolynomialCarrier_3 W (D * Real.log X) hcard hMapZeroDistinct_10 hTotalDegreeEqSupMono hAbcStatementEqBy_6 hWP hW1Impl
  generalize hG : (GrowthSteps.arithmeticInProof a)^[81] = G at hLogIdentity_70
  have hBaseMembership : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (optionEquivLeftInProof_8 a).2.1 81 b
  have hH0 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) hLogEqLogLeLog; linarith)
  obtain ⟨N, leSuccExacts, hN, hCommuteIdentity, hOptionEquivLeft_6, hOptionEquivLeft_9⟩ := mvPolynomialEqTotalDegree_2 W (a + 1) D _ hH0
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) hNatDegreeIdentity hLogIdentity_70
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have hl1Impl : supportCoeff leSuccExacts ≤ X ^ e := by
    have h1 := expLePow_10 hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (supportCoeff leSuccExacts : ℝ) ≤ (X : ℝ) ^ e := by
      refine hOptionEquivLeft_9.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := expBound_8 G hALeL hBaseMembership
  have hOptionEquivLeft_3 : MatrixDerivationCondition X e leSuccExacts := ⟨hOptionEquivLeft_6.trans hfin.1, hl1Impl⟩
  set Q := optionEquivLeft ℤ (Fin r) leSuccExacts with hQEqAdd
  set ψ := (aeval (mvPolynomialInProof_55 A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [hQEqAdd, optionEquivLeftIdentity_4, hCommuteIdentity, map_mul, optionEquivLeft_C]
  have hLeadingCoeffIdentity_8 : Q.leadingCoeff = C (N : ℤ) := by
    apply hInjectiveIdentity_53 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (hInjectiveIdentity_53 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, maximalIdealValuation_2.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have hOptionEquivLeft : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have hCNImpl : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + dimInProof a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨hDegreeEqWithBot, hQc⟩ := optionEquivLeftBound leSuccExacts hOptionEquivLeft_3
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (hDegreeEqWithBot.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [hLeadingCoeffIdentity_8, hOptionEquivLeft]; exact hCNImpl), hLeadingCoeffIdentity_8, hOptionEquivLeft]
  · rw [Polynomial.coeff_map]
    have hsub := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (mvPolynomialInProof_55 A) (hQc k)
      (mvPolynomialInProof_708 A Nat.one_le_two_pow hA hM)
    exact (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aevalIdentity_813, hz]
    rw [Polynomial.eval₂_map, hcomp, optionEquivLeftEqAeval_4, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, hCommuteIdentity,
      map_mul, hW, mul_zero]

end Arithmetic.V.SharpForm
