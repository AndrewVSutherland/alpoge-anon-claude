module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.NatAbsBound
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.SMembership
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.SpecialisesIdentity
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CardNeZero
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace ValuationConditionCondition_4

theorem boundedDegreeCard_24 {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    Bounded (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, Bounded (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (boundedDegree_2 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (boundedDegree_2 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (boundedDegree_2 ι ι 0 0 0 0).2.2.1 a
      have htermImpl := (boundedDegree_2 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have hBoundedDegreeIdentity_12 := (boundedDegree_2 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) htermImpl
      exact (boundedDegree_2 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 hBoundedDegreeIdentity_12 ih
  simpa using key Finset.univ

theorem algOfSizeCard_2 {G : ℕ → ℕ} (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, AlgOfSize h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    AlgOfSize (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : Bounded (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (boundedDegree_2 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => algOfSize (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, boundedDegreeCard_24 s hs, h1, by simp, by simp⟩

end ValuationConditionCondition_4

open ValuationConditionCondition_4 in
theorem algebraicClosureLetI : ValuationConditionCondition_4 := by
  intro G G' hJImpl hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := hJImpl.1
  have hL := hT.1
  have toSInProof := hL.2.1
  have integralNormalizationInProof := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : Specialises w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, mvPolynomialIdentity_7 (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, Bounded (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := mvPolynomialIdentity_7 (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := natAbsBound_13 hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have hDerivativeIdentity_2 : g ≤ G g := bBound_2 hG g
  set specInProof_20 := G (n * G^[4] g + g + 1 + n) with hSizeBoundIdentity
  have hY : ∀ k, AlgOfSize specInProof_20 E.y (y k) := fun k =>
    algOfSizeCard_2 toSInProof E w (fun i => algOfSize (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hAlgOfSizeIsIntegral : ∀ (h : ℕ) (u : E.K), AlgOfSize h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded ((G (h + specInProof_20 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + specInProof_20 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have hfam : E.FamImpl (h + specInProof_20 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact algOfSize (by omega) hu
      · exact algOfSize (by omega) (hY k)
    have hDepPos_3 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, hR0Impl, hRb, aevalInProof_82⟩ := integralNormalizationInProof E _ _ _ hfam hDepPos_3
    obtain ⟨P, hPb, hAsIdealIff, hSMembership_9, hSMembership_10⟩ := sMembership_34 y hind u hui hRb hR0Impl aevalInProof_82
    obtain ⟨s, hs, hsr⟩ := hSMembership_10 L' y'
    exact ⟨P, hPb, hAsIdealIff, hSMembership_9, s, hs, hsr⟩
  have hcoord : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + specInProof_20 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, hAsIdealIff, -, s, hs, hsr⟩ := hAlgOfSizeIsIntegral g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, hAsIdealIff, s, hs, hsr⟩
  choose idealInProof_3 hPc sc hscImpl idealHcoord using hcoord
  set submoduleMatrix := G (g + specInProof_20 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => Specialises (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have hSmem : ∀ v, Spec v → v ∈ S := fun v hvImpl => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => idealHcoord i (v i) ?_, hvImpl⟩
    have hfunImpl : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have hElimIdentity_6 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have hAevalIdentity_4 := hvImpl (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (idealInProof_3 i))
      (by rw [aeval_rename, hfunImpl]; exact hPc i)
    rw [aeval_rename, hElimIdentity_6] at hAevalIdentity_4
    exact hAevalIdentity_4
  have hRootsIdentity : S.card ≤ submoduleMatrix ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => hscImpl i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have hNeInProof : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp hvImpl).2
  obtain ⟨t, ht, htS⟩ := cardNeZero_7 _ hNeInProof
  have htbImpl : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * submoduleMatrix) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ submoduleMatrix ^ n := hRootsIdentity
      _ ≤ (2 ^ submoduleMatrix) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * submoduleMatrix) := by rw [← pow_mul, mul_comm]
  set tendstoGtAtTop_2 : ι → ℤ := fun i => (t i : ℤ) with htzImpl
  set u : E.K := ∑ i, (tendstoGtAtTop_2 i : E.K) * w i with starProjectionInProof
  have hu : AlgOfSize (G (n * submoduleMatrix + g + 1 + n)) E.y u :=
    algOfSizeCard_2 toSInProof E w (fun i => algOfSize (Nat.le_add_left _ _) (hw.2.2 i)) tendstoGtAtTop_2
      (fun i => (htbImpl i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (tendstoGtAtTop_2 i)).mul (hint i)
  obtain ⟨P, hPb, hAsIdealIff, hSMembership_9, -⟩ := hAlgOfSizeIsIntegral _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (tendstoGtAtTop_2 i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have hContinuousIdentity : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have hstalk : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (tendstoGtAtTop_2 i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have hHEqEval : aeval w (aeval F P) = 0 := by rw [hcomp, hContinuousIdentity]; exact hAsIdealIff
  have coneInProof_47 : Bounded (G' g) (aeval F P) := by
    have hF : ∀ o, Bounded (n * submoduleMatrix + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (boundedDegree_2 ι ι _ _ (F none) 0).1 ?_ (boundedDegreeCard_24 tendstoGtAtTop_2 htbImpl)
        rw [← hn]
        have := Nat.le_add_right (n * submoduleMatrix) (n * G^[4] g)
        omega
      · refine (boundedDegree_2 ι ι _ _ (F (some k)) 0).1 ?_ (boundedDegreeCard_24 (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * submoduleMatrix)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFilterGtMvPolynomial, -⟩ :=
      boundedDegree_2 (Option (Fin r)) ι ((G (G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g + 1) + 2) ^ (r + 3))
        (n * submoduleMatrix + n * G^[4] g + g + 1 + n) P P
    refine (boundedDegree_2 ι ι _ _ (aeval F P) 0).1 ?_ (hFilterGtMvPolynomial hPb F hF)
    obtain ⟨hlt, -, -, hmono, hclImpl, -, -, -, hPowEqLeTrans_5, -, -⟩ := iterateSuccPos G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hclImpl i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hclImpl i g a b ha hb).2.1
    have submoduleInProof_12 : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hclImpl i g a b ha hb).2.2.1
    have SubringMvPolynomialCondition : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (hclImpl i g a a ha ha).2.2.2.2.2
    have ofNatCond : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have coeffEqSupport : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans ofNatCond) hi
    have hPowEqLeRfl_17 : g ≤ G^[0] g := le_rfl
    have hPowIdentity_415 : n ≤ G^[0] g := hw.2.1
    have hPowEqLeRfl_22 : G g ≤ G^[1] g := le_rfl
    have hPowEqHr : r ≤ G^[1] g := hr
    have addBound_3 : n * G^[4] g ≤ G^[5] g := M 4 (up hPowIdentity_415 (by norm_num)) le_rfl
    have addLePow_2 : n * G^[4] g + g ≤ G^[6] g := A 5 addBound_3 (up hPowEqLeRfl_17 (by norm_num))
    have powerSeriesCardLe : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 addLePow_2 (coeffEqSupport 1 (by norm_num) 6 (by norm_num))
    have argumentInProof_5 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 powerSeriesCardLe (up hPowIdentity_415 (by norm_num))
    have naturalInProof_2 : specInProof_20 ≤ G^[9] g := SubringMvPolynomialCondition 8 argumentInProof_5
    have dimInProof_2 : g + specInProof_20 ≤ G^[10] g := A 9 (up hPowEqLeRfl_17 (by norm_num)) naturalInProof_2
    have dimInProof_5 : g + specInProof_20 + G g ≤ G^[11] g := A 10 dimInProof_2 (up hPowEqLeRfl_22 (by norm_num))
    have mulVecLinArithmeticAction : g + specInProof_20 + G g + 1 ≤ G^[12] g := A 11 dimInProof_5 (coeffEqSupport 1 (by norm_num) 11 (by norm_num))
    have hSubmoduleMatrixIdentity_107 : submoduleMatrix ≤ G^[13] g := SubringMvPolynomialCondition 12 mulVecLinArithmeticAction
    have hLogEqBy_40 : n * submoduleMatrix ≤ G^[14] g := M 13 (up hPowIdentity_415 (by norm_num)) hSubmoduleMatrixIdentity_107
    have lieClosure : n * submoduleMatrix + g ≤ G^[15] g := A 14 hLogEqBy_40 (up hPowEqLeRfl_17 (by norm_num))
    have hMinpolyNatDegree : n * submoduleMatrix + g + 1 ≤ G^[16] g := A 15 lieClosure (coeffEqSupport 1 (by norm_num) 15 (by norm_num))
    have hLeRflIdentity_28 : n * submoduleMatrix + g + 1 + n ≤ G^[17] g := A 16 hMinpolyNatDegree (up hPowIdentity_415 (by norm_num))
    have hUBound : G (n * submoduleMatrix + g + 1 + n) ≤ G^[18] g := SubringMvPolynomialCondition 17 hLeRflIdentity_28
    have hSubmoduleMatrixIdentity_76 : G (n * submoduleMatrix + g + 1 + n) + specInProof_20 ≤ G^[19] g := A 18 hUBound (up naturalInProof_2 (by norm_num))
    have hLamEqPowLePowRight_3 : G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g ≤ G^[20] g := A 19 hSubmoduleMatrixIdentity_76 (up hPowEqLeRfl_22 (by norm_num))
    have hSubmoduleMatrixIdentity_67 : G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g + 1 ≤ G^[21] g := A 20 hLamEqPowLePowRight_3 (coeffEqSupport 1 (by norm_num) 20 (by norm_num))
    have hSubmoduleMatrixIdentity_66 : G (G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g + 1) ≤ G^[22] g := SubringMvPolynomialCondition 21 hSubmoduleMatrixIdentity_67
    have l23 : G (G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 hSubmoduleMatrixIdentity_66 (coeffEqSupport 2 (by norm_num) 22 (by norm_num))
    have hPowEqLeRfl_24 : r + 3 ≤ G^[23] g := up (A 1 hPowEqHr (coeffEqSupport 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have hSubmoduleMatrixEqSubmodule_4 : (G (G (n * submoduleMatrix + g + 1 + n) + specInProof_20 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := submoduleInProof_12 23 l23 hPowEqLeRfl_24
    have hSubmoduleMatrixEqAddBound : n * submoduleMatrix + n * G^[4] g ≤ G^[15] g := A 14 hLogEqBy_40 (up addBound_3 (by norm_num))
    have hDvdIdentity_2 : n * submoduleMatrix + n * G^[4] g + g ≤ G^[16] g := A 15 hSubmoduleMatrixEqAddBound (up hPowEqLeRfl_17 (by norm_num))
    have hSubmoduleMatrixIdentity_70 : n * submoduleMatrix + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 hDvdIdentity_2 (coeffEqSupport 1 (by norm_num) 16 (by norm_num))
    have hSubmoduleMatrixIdentity_119 : n * submoduleMatrix + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 hSubmoduleMatrixIdentity_70 (up hPowIdentity_415 (by norm_num))
    have hSpec_2 := M 24 hSubmoduleMatrixEqSubmodule_4 (up hSubmoduleMatrixIdentity_119 (by norm_num))
    have hSpec_3 := A 25 (up hSubmoduleMatrixEqSubmodule_4 (by norm_num)) hSpec_2
    calc _ ≤ G^[26] g := hSpec_3
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ jump G g := by simpa using hPowEqLeTrans_5 1 (by norm_num) g
      _ ≤ G' g := by simpa using hJImpl.2 g
  have hhx := hx' _ coneInProof_47 hHEqEval
  rw [← AlgHom.comp_apply, comp_aeval, hstalk] at hhx
  obtain ⟨v, hvImpl, hvt⟩ := specialisesIdentity y hind w hint tendstoGtAtTop_2 (P.map (Int.castRingHom ℚ))
    (by rw [aevalIdentity_69]; exact hAsIdealIff) hSMembership_9 y' _ (by
      rw [aevalIdentity_69]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (hSmem v hvImpl)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [tendstoGtAtTop_2] using hvt

end Corollaries.LogCotangent
