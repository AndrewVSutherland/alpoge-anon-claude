import P.DiophantineApplications.DirectionalValuations.IsNonePadicAlgCl
import P.DiophantineApplications.DirectionalValuations.BaseSubalgebraTermK

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section CharZeroIsAlgClosedCondition_9
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  (Q : TendstoFinsetSumCondition (A.c j))
local notation "K" => PadicAlgCl p

def hubImpl (x : Q.V) : DualNumberDirTopPortData A j x.1.1 x.1.2 (comapEqValuation Q.Z x.1.2) :=
  (starAddBound A j x.2.2.2.1 _ (Q.normLtSubalgebra x) fun _ _ h => by rw [comapEqValuation, comapEqValuation, triTransLtEq h]).some
abbrev MvPolynomialIsHomogeneousCondition_2 : Type := Σ x : Q.V, (hubImpl Q x).S.Dir
def mvPolynomialInProof_6 (e e' : MvPolynomialIsHomogeneousCondition_2 Q) : Prop := e.2 = (hubImpl Q e.1).top ∧ Q.IdealSpanCardCondition e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (hubImpl Q e'.1).totalDegreeIffEval e.1.1.1

theorem topInProof_53 (x : Q.V) : SubmoduleMvPolynomialCondition (A.c j) x.1.1 x.1.2 true ∧
    NumberFieldCloseLogHeightSetupData A j x.1.1 x.1.2 true ((hubImpl Q x).S.w (hubImpl Q x).top) := by
  have h := ((hubImpl Q x).side (hubImpl Q x).top).1
  rw [(hubImpl Q x).hTopEqA] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem allSideEq (x : Q.V) (d : (hubImpl Q x).S.Dir) (hd : d ≠ (hubImpl Q x).top) :
    comapEqValuation Q.Z x.1.2 ((hubImpl Q x).isMaximalIffAlgebraMap d) = (hubImpl Q x).isMaximalIffAlgebraMap d ∧ SubmoduleMvPolynomialCondition (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2 false ∧
    NumberFieldCloseLogHeightSetupData A j ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2 false ((hubImpl Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (hubImpl Q x).all d hd
  have e := ((hubImpl Q x).hTopDistinct _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.normLtSubalgebra x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((hubImpl Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem topDistinct_8 {e e' : MvPolynomialIsHomogeneousCondition_2 Q} (h : mvPolynomialInProof_6 Q e e') : e'.2 ≠ (hubImpl Q e'.1).top ∧ (hubImpl Q e'.1).isMaximalIffAlgebraMap e'.2 = e.1.1.1 := by
  have := (hubImpl Q e'.1).hTopDistinct _ h.2.2.1
  rw [Q.unfoldIdealInclusionEq e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem topDistinct_10 (x : Q.V) (h : x.1.1 = 0) :
    (hubImpl Q x).totalDegreeIffEval 0 ≠ (hubImpl Q x).top ∧ (hubImpl Q x).isMaximalIffAlgebraMap ((hubImpl Q x).totalDegreeIffEval 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ rangeLeStar 0 x.1.2 := ⟨Q.zero, bMembership_7 x.2.2.2.1.2.1⟩
  have := (hubImpl Q x).hTopDistinct 0 (by simp [h])
  rwa [comapEqValuation, if_pos ⟨0, hm⟩, selEqZero hm] at this

theorem tendstoGtAtTop_3 (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (hubImpl Q x).S.Dir) (hd : (hubImpl Q x).isMaximalIffAlgebraMap d = 0) :
    MeasureSubgroupEquivCondition (hubImpl Q x).S d ∧ A.drop (j, (hubImpl Q x).isMaximalIffAlgebraMap d) ((hubImpl Q x).S.w d) ≤ 0 := by
  refine ⟨ifNegNormPosIff A j hc (h ▸ x.2.2.2.1) _ d (by rw [(hubImpl Q x).finsuppStrictBound, h]) (hd ▸ ((hubImpl Q x).side d).1), ?_⟩
  by_cases e : d = (hubImpl Q x).top
  · subst e
    rw [(hubImpl Q x).hTopEqA]
    exact (dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2).2.2.2 rfl
  · exact (dropBound_2 A j (allSideEq Q x d e).2.1 (allSideEq Q x d e).2.2).2.2.1 hc hd

theorem existsMvPolynomialTop (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', mvPolynomialInProof_6 Q ⟨x, (hubImpl Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 _ h
  obtain ⟨y, e, hy⟩ := Q.normIdentity_37 x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (hubImpl Q y).totalDegreeIffEval x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem addBound_34 (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (hZImpl : ∀ a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → SubmoduleMvPolynomialCondition (A.c j) a ρ true →
      NumberFieldCloseLogHeightSetupData A j a ρ true w → Q.IdealSpanCardCondition ρ σ → SrcSubMembershipConstSrcData (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → subalgebraInProof (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.PlacePrimrecSuccCondition_2 (T' a) (j, a) w') : Nonempty (cardCharZero A base T j) := by
  obtain ⟨matrixInProof_30, t0, matrixInProof_26, submoduleInProof_36⟩ := Q.top
  obtain ⟨xl, analyticAtInProof, ln, lieSubalgebraLieSpan⟩ := Q.low
  have mono : ∀ {a w w'}, SrcSubMembershipConstSrcData (T' a) w w' → SrcSubMembershipConstSrcData (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have hFalseNeTrue : ∀ {a w}, A.PlacePrimrecSuccCondition_2 (T' a) (j, a) w → A.PlacePrimrecSuccCondition_2 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have depInProof_51 : ∀ e e', mvPolynomialInProof_6 Q e e' → (hubImpl Q e.1).isMaximalIffAlgebraMap e.2 = (hubImpl Q e'.1).isMaximalIffAlgebraMap e'.2 ∧
      SrcSubMembershipConstSrcData (T (j, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2)) ((hubImpl Q e.1).S.w e.2) ((hubImpl Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (hubImpl Q x).top := h.1
    obtain ⟨h1, h2⟩ := topDistinct_8 Q h
    have h3 := (allSideEq Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(hubImpl Q x).hTopEqA]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (topInProof_53 Q x).1 (topInProof_53 Q x).2 h.2.1)⟩
  have zModMatrix_6 : ∀ e e', mvPolynomialInProof_6 Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.mvPolynomialEqZero_3 _ (by simpa [h0] using h.2.2.1)
  have logLeLogHeight : ∀ a ∈ Q.Z, subalgebraInProof (A.c j) a → ∃ e : MvPolynomialIsHomogeneousCondition_2 Q, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2 = a ∧
      A.PlacePrimrecSuccCondition_2 (T' a) (j, a) ((hubImpl Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨g0Impl, h0, -⟩ := Q.factorialBound
    obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 0 ⟨g0Impl, h0, by simpa using (Q.idealMembership g0Impl h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.normIdentity_37 ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (hubImpl Q x).hTopDistinct a hx
    have hm : a ∈ Q.Z ∩ cbImpl a 0 := ⟨ha, bMembership_9 _ _⟩
    have h3 : comapEqValuation Q.Z x.1.2 a = a := by
      rw [comapEqValuation, Q.idealInclusion ha hn, if_pos ⟨a, hm⟩]
      simpa [cbImpl, sub_eq_zero] using (selMemS ⟨a, hm⟩).2
    have h4 := (allSideEq Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (hubImpl Q x).totalDegreeIffEval a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.idealMembership g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.adjoinIntegralClosure
    S := fun x => (hubImpl Q x).S
    src := fun e => (j, (hubImpl Q e.1).isMaximalIffAlgebraMap e.2)
    mvPolynomialEqLam := ?_
    Edge := fun e e' => mvPolynomialInProof_6 Q e e' ∨ mvPolynomialInProof_6 Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨matrixInProof_30, (hubImpl Q matrixInProof_30).top⟩
      | false => ⟨xl, (hubImpl Q xl).totalDegreeIffEval 0⟩
    hSrcIdentity := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (hubImpl Q x).top
    toFunInvFun := fun x b => if b then (hubImpl Q x).top else (hubImpl Q x).totalDegreeIffEval 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    hNeInProof_4 := ?_
    subCard := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (hubImpl Q x).top
    · subst e
      have h := dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2
      refine ⟨?_, ((hubImpl Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(hubImpl Q x).hTopEqA]
      exacts [h.1, h.2.1]
    · have h := dropBound_2 A j (allSideEq Q x d e).2.1 (allSideEq Q x d e).2.2
      exact ⟨h.1, ((hubImpl Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (depInProof_51 e e' h).1, (depInProof_51 e e' h).2⟩
    · exact ⟨Prod.ext rfl (depInProof_51 e' e h).1.symm, (depInProof_51 e' e h).1 ▸ lenInProof_7 (depInProof_51 e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (topDistinct_10 Q xl analyticAtInProof).2
    · exact Prod.ext rfl ((hubImpl Q matrixInProof_30).hTopEqA.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (allSideEq Q xl _ (topDistinct_10 Q xl analyticAtInProof).1).2
      rw [(topDistinct_10 Q xl analyticAtInProof).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (maxLtOfLtOfLe_2 A j hw) ln)
    · have h := topInProof_53 Q matrixInProof_30
      exact lenInProof_7 (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (maxLtOfLtOfLe_2 A j hw) (t0 ▸ h.1) (t0 ▸ h.2) matrixInProof_26))
  · rintro ⟨x, d⟩
    by_cases e : d = (hubImpl Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := existsMvPolynomialTop Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := submoduleInProof_36 x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, s3Impl⟩ := allSideEq Q x d e
    obtain ⟨a1, a2⟩ := (hubImpl Q x).all d e
    by_cases hNeInProof : (Q.Z ∩ rangeLeStar ((hubImpl Q x).isMaximalIffAlgebraMap d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (baseInProof_18 A j base s2 s3Impl fun a ha => ?_)))
      have hi := subalgebraInProof_157 x.2.2.2.1 a1 (fun h => hNeInProof ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => hNeInProof ⟨a, hZImpl a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [comapEqValuation, if_pos hNeInProof] at s1
    have hz : (hubImpl Q x).isMaximalIffAlgebraMap d ∈ Q.Z := s1 ▸ (selMemS hNeInProof).1
    have inner : ¬ subalgebraInProof (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : MvPolynomialIsHomogeneousCondition_2 Q) = ⟨xl, (hubImpl Q xl).totalDegreeIffEval 0⟩ := by
      intro hi hg
      have b0Impl : (hubImpl Q x).isMaximalIffAlgebraMap d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.mvPolynomialEqZero_3 x (by simpa [b0Impl] using a1)
      obtain rfl := lieSubalgebraLieSpan x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [b0Impl] at a2
      exact ⟨fun h => hi ⟨by simp [b0Impl], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.finitePlaceEqFinrank _ hb
      by_cases hc : ‖A.c j‖ < max ‖(hubImpl Q x).isMaximalIffAlgebraMap d‖ ‖g‖
      · rw [Q.idealInclusion hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.idealMembership g hg).1, (Q.idealMembership g hg).2, hc⟩, s1⟩, (hubImpl Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.idealMembership g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : subalgebraInProof (A.c j) ((hubImpl Q x).isMaximalIffAlgebraMap d)
      · exact Or.inr (Or.inr (Or.inr (hFalseNeTrue (hE _ hz _ _ s2 s3Impl hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := existsMvPolynomialTop Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := submoduleInProof_36 x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := tendstoGtAtTop_3 Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (hubImpl Q e.1).hTopEqA, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, zModMatrix_6 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := tendstoGtAtTop_3 Q hc.1 e.1 (zModMatrix_6 e' e h hc.2) e.2 ((topDistinct_8 Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, zModMatrix_6 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := tendstoGtAtTop_3 Q (hb rfl) xl analyticAtInProof _ (topDistinct_10 Q xl analyticAtInProof).2
      rw [(topDistinct_10 Q xl analyticAtInProof).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, analyticAtInProof⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := tendstoGtAtTop_3 Q hc matrixInProof_30 t0 _ ((hubImpl Q matrixInProof_30).hTopEqA.trans t0)
        rw [(hubImpl Q matrixInProof_30).hTopEqA.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(hubImpl Q x).hTopEqA]
    exact (dropBound_2 A j (topInProof_53 Q x).1 (topInProof_53 Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := primrecSuccBound_3 _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := logLeLogHeight a (hZImpl a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := logLeLogHeight a (hZImpl a hi h) hi
    exact ⟨e, Prod.ext rfl h1, hFalseNeTrue h2⟩

theorem baseInProof_13 (A : GenIndexLocRedData l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (cardCharZero A base T j) := by
  choose R hR hR' using fun a => existsSubalgebra_5 A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have hZImpl := (subalgebraDistinct_4 A j base hb).insert 0
  obtain ⟨G, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := normIdentity_44 (A.c j) (A.H j).thin _
    ((hZImpl.biUnion fun a _ => hR a).union (hZImpl.image2 (· - ·) hZImpl))
  have ok : ∀ z ∈ insert 0 {a | subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}, subalgebraInProof (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine addBound_34 ⟨_, G, hZImpl, Set.mem_insert _ _, ok, g1, g2, continuousLinearMapInProof, fun z hz z' hz' hNeInProof => subgroupInProof_2 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 hNeInProof) ((triImpl z 0 z').trans_lt (max_lt
      (by simpa using valuationLtOne_8 (ok z hz)) (by simpa using valuationLtOne_8 (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := subgroupInProof_2 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := subgroupInProof_2 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end CharZeroIsAlgClosedCondition_9

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
