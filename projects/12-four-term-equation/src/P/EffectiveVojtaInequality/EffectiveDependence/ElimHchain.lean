module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma supportCoeffBound_13 {σ : Type} (A B : MvPolynomial σ ℤ) :
    supportCoeff_2 (A + B) ≤ supportCoeff_2 A + supportCoeff_2 B := by
  unfold supportCoeff_2
  calc ∑ a ∈ (A + B).support, ((A + B).coeff a).natAbs
      ≤ ∑ a ∈ (A + B).support, ((A.coeff a).natAbs + (B.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (A.coeff a) (B.coeff a)
    _ = ∑ a ∈ (A + B).support, (A.coeff a).natAbs + ∑ a ∈ (A + B).support, (B.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_)
          (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_) <;>
        · rw [mem_support_iff]
          exact fun h' => h (by rw [h', Int.natAbs_zero])

private lemma supportCoeffBound_27 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (by gcongr)

private lemma supportCoeffLeNatAbs_2 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial s c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private lemma supportCoeffIdentity_2 {σ : Type} (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg]

private lemma supportCoeffBound_57 {σ τ : Type} (L : MvPolynomial σ ℤ →ₗ[ℤ] MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ)
    (K k : ℕ) (hL : ∀ s ∈ P.support, supportCoeff_2 (L (monomial s (P.coeff s))) ≤ K * (P.coeff s).natAbs ∧
      (L (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + k) :
    supportCoeff_2 (L P) ≤ K * supportCoeff_2 P ∧ (L P).totalDegree ≤ P.totalDegree + k := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, ← P.as_sum]
  refine ⟨(supportCoeffBound_27 _ _).trans ?_, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => (hL s hs).2)⟩
  rw [supportCoeff_2, Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => (hL s hs).1

private lemma supportCoeffLeTotalDegree_3 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (pderiv i P) ≤ P.totalDegree * supportCoeff_2 P ∧ (pderiv i P).totalDegree ≤ P.totalDegree := by
  simpa using supportCoeffBound_57 (pderiv i).toLinearMap P P.totalDegree 0 fun s hs => by
    have hdegImpl : Finsupp.degree s ≤ P.totalDegree := le_totalDegree hs
    have hsi : s i ≤ Finsupp.degree s := by
      simpa using Finsupp.degree_mono (show Finsupp.single i (s i) ≤ s from fun j => by
        by_cases h : j = i <;> simp [h])
    refine ⟨?_, ?_⟩
    · change supportCoeff_2 (pderiv i (monomial s (P.coeff s))) ≤ _
      simp only [pderiv_monomial, supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hsi.trans hdegImpl)
    · change (pderiv i (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + 0
      rw [pderiv_monomial, add_zero]
      exact (totalDegree_monomial_le _ _).trans
        ((Finsupp.degree_mono tsub_le_self).trans hdegImpl)

private lemma supportCoeffIdentity_4 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f P) ≤ supportCoeff_2 P := by
  simpa using (supportCoeffBound_57 (rename (R := ℤ) f).toLinearMap P 1 0 fun s hs => by
    refine ⟨by rw [AlgHom.toLinearMap_apply, rename_monomial, supportCoeffLeNatAbs_2, one_mul], ?_⟩
    rw [AlgHom.toLinearMap_apply, add_zero]
    exact (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))).1

private lemma supportCoeffBound_40 {σ : Type} (j : σ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * X j) ≤ supportCoeff_2 P := by
  simpa using (supportCoeffBound_57 (LinearMap.mulRight ℤ (X j : MvPolynomial σ ℤ)) P 1 1 fun s hs => by
    simp only [LinearMap.mulRight_apply, X, monomial_mul_monomial, mul_one, supportCoeffLeNatAbs_2, one_mul, le_refl,
      true_and]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    exact Nat.add_le_add_right (le_totalDegree hs) 1).1

private lemma mvPolynomialIdentity_9 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (v : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ ℤ)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := ℤ) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

private lemma boundedDegree {σ : Type} {a b : ℕ} (hab : a ≤ b) {P : MvPolynomial σ ℤ} (hP : Bounded a P) :
    Bounded b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hx : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree hab hb, he⟩

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

theorem elimHchain : LiftCountCondition_4 := by
  intro G G' hL hA hR hS E g D x hD hx
  obtain ⟨P, hPb, hP0, hP1⟩ := hS E g x hx
  let v : Option E.τ → E.K := fun o => o.elim x E.y
  let w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i => D (E.y i)
  have hchain : aeval v (pderiv none P) * D x + ∑ i, aeval v (pderiv (some i) P) * D (E.y i) = 0 := by
    have := mvPolynomialIdentity_9 D v P
    rw [hP0, map_zero, Fintype.sum_option] at this
    exact this.symm
  let N : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)
  let B : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P)
  have hB : aeval w B = aeval v (pderiv none P) := by simp [B, w, aeval_rename]
  have hN : aeval w N = -∑ i, aeval v (pderiv (some i) P) * D (E.y i) := by simp [N, w, aeval_rename]
  set L := g + 2 * G g + 1 with hLdef
  have hpd : ∀ o, supportCoeff_2 (pderiv o P) ≤ G g * 2 ^ G g ∧ (pderiv o P).totalDegree ≤ G g := fun o => by
    obtain ⟨h1, h2⟩ := supportCoeffLeTotalDegree_3 o P
    exact ⟨h1.trans (Nat.mul_le_mul hPb.1 hPb.2), h2.trans hPb.1⟩
  have hpowImpl : G g * 2 ^ G g ≤ 2 ^ L ∧ g * (G g * 2 ^ G g) ≤ 2 ^ L := by
    have h1 : G g * 2 ^ G g ≤ 2 ^ G g * 2 ^ G g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h2 : g * (G g * 2 ^ G g) ≤ 2 ^ g * (2 ^ G g * 2 ^ G g) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
    rw [← pow_add] at h1 h2
    rw [← pow_add] at h2
    exact ⟨h1.trans (Nat.pow_le_pow_right two_pos (by omega)), h2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  have hBBound_6 : Bounded L B :=
    ⟨(totalDegree_rename_le _ _).trans ((hpd none).2.trans (by omega)),
      (supportCoeffIdentity_4 _ _).trans ((hpd none).1.trans hpowImpl.1)⟩
  have hMulIdentityEqSqrt : Bounded L N := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : _ → _ ⊕ E.τ) (pderiv (some i) P)).trans (hpd (some i)).2
      omega
    · show supportCoeff_2 N ≤ 2 ^ L
      calc supportCoeff_2 N = supportCoeff_2 (∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := supportCoeffIdentity_2 _
        _ ≤ ∑ i, supportCoeff_2 (rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := supportCoeffBound_27 _ _
        _ ≤ ∑ _i : E.τ, G g * 2 ^ G g := Finset.sum_le_sum fun i _ =>
            (supportCoeffBound_40 _ _).trans ((supportCoeffIdentity_4 _ _).trans (hpd _).1)
        _ = Fintype.card E.τ * (G g * 2 ^ G g) := by simp
        _ ≤ g * (G g * 2 ^ G g) := Nat.mul_le_mul_right _ hD.1
        _ ≤ 2 ^ L := hpowImpl.2
  have hq : QuotOfSize L w (D x) :=
    ⟨N, B, hMulIdentityEqSqrt, hBBound_6, by rw [hB]; exact hP1, by rw [hB, hN]; linear_combination hchain⟩
  have hgg : g ≤ G g := by have := mulLePow_3 hL.1 g; omega
  have hw : ∀ l, AlgOfSize L E.y (w l) := by
    rintro ((_ | i) | i)
    · exact algOfSize hx (by omega)
    · exact algOfSize ((hA E g x x hx hx).2.2.2.2.1 i) (by omega)
    · exact algOfSize (hD.2.2 i) (by omega)
  refine algOfSize ((hR E L _).1 w (D x) hw hq) ?_
  have hidImpl : id ≤ G := fun b => by have := mulLePow_3 hL.1 b; simp only [id]; omega
  have h3 : G^[3] g ≤ G^[99] g := Function.monotone_iterate_of_id_le hidImpl (by norm_num : 3 ≤ 99) g
  have monicInProof_37 : L ≤ G (G g) := by have := mulLePow_3 hL.1 (G g); omega
  calc G L ≤ G (G (G g)) := hL.1.1 monicInProof_37
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := h3
    _ ≤ G' g := hL.2 g

end Arithmetic.V.EffectiveForm.SizeCalculus
