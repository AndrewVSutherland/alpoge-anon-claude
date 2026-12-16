module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma powBoundLe_2 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (mulLePow_3 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma mvPolynomialIdentity_3 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set hToOverEqSpecIdentity : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval hToOverEqSpecIdentity P : K) = aeval w P := comp_aeval_apply hToOverEqSpecIdentity z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval hToOverEqSpecIdentity P) = aeval (fun l ↦ z.φ (hToOverEqSpecIdentity l)) P :=
    comp_aeval_apply hToOverEqSpecIdentity z.φ.toIntAlgHom P
  have hvImpl : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [PointImpl.val]
  refine ⟨h1 ▸ (aeval hToOverEqSpecIdentity P).2, ?_⟩
  rw [← h1, hvImpl, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (hvImpl (hToOverEqSpecIdentity l)).symm)

private lemma algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [PointImpl.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  simp only [PointImpl.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem liftCondition : LiftCondition_52 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw hSfLeMul hSEqRange
  have hq : ∀ f ∈ S, QuotOfSize (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (hSfLeMul.2 f hf) (hSEqRange f hf)
  choose a b ha hb hb0Impl hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := mulLePow_3 hL.1 (G g)
    have h6Impl := powBoundLe_2 hL g
    have h7 := hw.2.1
    have h8Impl := hSfLeMul.1
    omega
  · have hg : g ≤ G' g := (mulLePow_3 hL.1 g).trans ((mulLePow_3 hL.1 _).trans (powBoundLe_2 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact algOfSize hg (hw.2.2 l)
    · refine algOfSize (powBoundLe_2 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ algOfSize (mulLePow_3 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, boundedDegreeMvPolynomial_2 _,
          hb f.1 f.2, hb0Impl f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (hb0Impl f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have hwA : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have hdA : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨haAImpl, hav⟩ := mvPolynomialIdentity_3 z w hwA (a f hf)
    obtain ⟨hMem_21, hbv⟩ := mvPolynomialIdentity_3 z w hwA (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (hb0Impl f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem haAImpl hdA
    have hNeInProof : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := algebraMapInProof_2 z hMem_21 hdA
      rw [mul_inv_cancel₀ (hb0Impl f hf), valuationEqOne, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : QuotOfSize (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, hNeInProof, by rw [← hbv, ← hav, ← algebraMapInProof_2 z hMem_21 hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast powBoundLe_2 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ valueNonneg_2 _)

end Arithmetic.V.EffectiveForm.Field
