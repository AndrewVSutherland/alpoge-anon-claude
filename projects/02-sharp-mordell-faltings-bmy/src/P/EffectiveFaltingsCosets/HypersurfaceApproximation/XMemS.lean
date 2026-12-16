module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.RootsCountTheory
open MvPolynomial Arithmetic.V.EffectiveForm

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def optionEquivLeftEqZero (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem addEqA_4 {H : MvPolynomial σ ℤ} (hH : Bounded e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), optionEquivLeftEqZero v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [optionEquivLeftEqZero]⟩

private theorem coeffLeSupport {H : MvPolynomial σ ℤ} (hH : Bounded e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem hIdentity_7 {H H' : MvPolynomial σ ℤ} (hH : Bounded e H) (hHImpl : Bounded e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (optionEquivLeftEqZero v) = H'.coeff (optionEquivLeftEqZero v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := addEqA_4 hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := addEqA_4 hHImpl ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem coeffMemIcc_2 {H : MvPolynomial σ ℤ} (hH : Bounded e H) (v : σ → Fin (e + 1)) :
    H.coeff (optionEquivLeftEqZero v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := coeffLeSupport hH (optionEquivLeftEqZero v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem mvPolynomialBoundedDegree (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (optionEquivLeftEqZero v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => coeffMemIcc_2 hH v) (fun H hH H' hHImpl h => hIdentity_7 hH hHImpl (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem toFinsetLeCard :
    (mvPolynomialBoundedDegree σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (mvPolynomialBoundedDegree σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (optionEquivLeftEqZero v)) (fun H hH => ?_)
          (fun H hH H' hHImpl h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => coeffMemIcc_2 ((Set.Finite.mem_toFinset (mvPolynomialBoundedDegree σ e)).1 hH) v
        · exact hIdentity_7 ((Set.Finite.mem_toFinset (mvPolynomialBoundedDegree σ e)).1 hH) ((Set.Finite.mem_toFinset (mvPolynomialBoundedDegree σ e)).1 hHImpl)
            (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

section Roots
variable {τ K : Type} [Fintype τ] [Field K]

private def specialiseImpl (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem specialiseEqAeval (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    (specialiseImpl y H).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  have : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom
      (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom).comp (optionEquivLeft ℤ τ).toAlgHom.toRingHom) =
      (aeval fun o : Option τ => o.elim x y).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

private theorem specialiseLeTotalDegree_2 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    (specialiseImpl y H).natDegree ≤ H.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem specialiseNeZero [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : specialiseImpl y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.1 (hy.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ)))
  exact (Polynomial.map_ne_zero_iff hinj).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 hH)

end Roots

private theorem finsuppLeCard {G : ℕ → ℕ} (hG : ValuationCondition G) {c m : ℕ} (hc : c ≤ m) :
    (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ G^[3] m := by
  set a := G m
  have h1 : (m + 2) ^ (m + 2) ≤ a := hG.2 m
  have hbase : 2 * 2 ^ m + 1 ≤ a := by
    have : 2 ^ (m + 2) ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ m := by positivity
    omega
  have hexpImpl : (m + 1) ^ (c + 1) ≤ a :=
    ((Nat.pow_le_pow_right (by omega) (by omega : c + 1 ≤ m + 2)).trans
      (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) _)).trans h1
  have hm : m ≤ a := ((Nat.le_self_pow (by omega : m + 2 ≠ 0) (m + 2)).trans' (by omega : m ≤ m + 2)).trans h1
  have hpos : 0 < a := by omega
  have hself : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans' (by omega : b ≤ b + 2)).trans (hG.2 b)
  calc (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ a ^ a * a :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos hexpImpl)) hm
    _ = a ^ (a + 1) := by rw [pow_succ]
    _ ≤ (a + 2) ^ (a + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G a := hG.2 a
    _ ≤ G (G a) := hself _
    _ = G^[3] m := rfl

theorem xMemS {G : ℕ → ℕ} (hG : ValuationCondition G) {τ K : Type} [Fintype τ] [Field K] [CharZero K]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hτ : Fintype.card τ ≤ m) :
    ∃ S : Finset K, S.card ≤ G^[3] m ∧ ∀ x, AlgOfSize m y x → x ∈ S := by
  classical
  set B := (mvPolynomialBoundedDegree (Option τ) m).toFinset
  refine ⟨B.biUnion fun H => (specialiseImpl y H).roots.toFinset, ?_, ?_⟩
  · calc (B.biUnion fun H => (specialiseImpl y H).roots.toFinset).card
        ≤ ∑ H ∈ B, (specialiseImpl y H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ B, m := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            ((specialiseLeTotalDegree_2 y H).trans ((Set.Finite.mem_toFinset (mvPolynomialBoundedDegree (Option τ) m)).1 hH).1))
      _ = B.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * 2 ^ m + 1) ^ (m + 1) ^ (Fintype.card τ + 1) * m := by
          refine Nat.mul_le_mul_right _ ?_
          simpa [Fintype.card_option] using toFinsetLeCard (σ := Option τ) (e := m)
      _ ≤ G^[3] m := finsuppLeCard hG hτ
  · rintro x ⟨H, hNeInProof, hb, logHeightLeFinrank⟩
    refine Finset.mem_biUnion.2 ⟨H, (Set.Finite.mem_toFinset (mvPolynomialBoundedDegree (Option τ) m)).2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialiseNeZero hy hNeInProof), Polynomial.IsRoot,
      specialiseEqAeval]
    exact logHeightLeFinrank

end Corollaries.LogCotangent.RootsCountTheory
