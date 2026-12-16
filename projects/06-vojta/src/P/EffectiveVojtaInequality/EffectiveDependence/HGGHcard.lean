module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private theorem supportBound_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem boundedDegreeRename_5 {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : Bounded g p) :
    Bounded (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (supportBound_11 _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have hidImpl : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (hidImpl b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (hidImpl g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def intermediateFieldInProof_42 (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (intermediateFieldInProof_42 ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def mvPolynomialIntermediateField_2 (ι : Type) : MvPolynomial ι ℚ →+* intermediateFieldInProof_42 ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem injectiveInProof_202 (ι : Type) : Function.Injective (mvPolynomialIntermediateField_2 ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (intermediateFieldInProof_42 ι) := charZero_of_injective_ringHom (injectiveInProof_202 ι)

private def mvPolynomialFractionRing_3 (ι : Type) : MvPolynomial ι ℤ →+* intermediateFieldInProof_42 ι :=
  (mvPolynomialIntermediateField_2 ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem injectiveInProof_111 (ι : Type) : Function.Injective (mvPolynomialFractionRing_3 ι) :=
  (injectiveInProof_202 ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aevalIdentity_43 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev intermediateFieldIndep (ι : Type) [Fintype ι] : FieldCharZeroCharZeroQuotData where
  K := intermediateFieldInProof_42 ι
  τ := ι
  y := mvPolynomialFractionRing_3 ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (mvPolynomialIntermediateField_2 ι).toRatAlgHom) (injectiveInProof_202 ι)
    convert this using 1
    funext i
    simp [mvPolynomialFractionRing_3]

private theorem renameNeZero {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem hGGHcard_2 : LiftCountCondition_8 := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have hfam : (intermediateFieldIndep ι).FamImpl (g + 1) (fun o => mvPolynomialFractionRing_3 ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), renameNeZero _, boundedDegreeRename_5 (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (mvPolynomialFractionRing_3 ι (f o)) (mvPolynomialFractionRing_3 ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((aevalIdentity_43 (mvPolynomialFractionRing_3 ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hC (intermediateFieldIndep ι) (g + 1) (Option ι) _ hfam (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, hH0, boundedDegree boundedDegree_138 ((bLePow_3 hL.1 g).trans (hL.2 g)), ?_⟩
  apply injectiveInProof_111 ι
  rw [map_zero]
  exact (aevalIdentity_43 (mvPolynomialFractionRing_3 ι) f H).symm.trans cardFinset

end Arithmetic.V.EffectiveForm.SizeCalculus
