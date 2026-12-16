module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

private theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (boundedDegree_2 (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (bLePow_3 hG b n).trans (mulLePow_3 hG _)

private theorem powBoundInProof_173 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (bLePow_3 hG b k)

private theorem aevalMemS_2 {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (hvImpl : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hvImpl l)

theorem ringHomKer_7 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ}
    (heightLeFinrank : AlgebraicIndependentFamCondition s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded s (H i)) (hH0 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (inlInr : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : LinearOrderFamCondition G) [LinearOrder ι] (hg : ∀ i, MvPolynomialAevalCondition_11 (localizationAwayMap K (D i)) y)
    (hsmImpl : ∀ i, SmoothChartCondition_2 (localizationAwayMap K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (localizationAwayMap K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := localizationAwayMap K (D i)) y)) (Unit →₀ B'))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := localizationAwayMap K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, hClosedIdentity_2, hsize⟩ := heightLeFinrank
  set E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have hmapImpl : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have listHeightLog : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (hH0 i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (localizationAwayMap K (D i)).toSubring = subringInProof_59 N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [hmapImpl]
        exact aevalMemS_2 _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [subringInProof_59, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 inlInr.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := hClosedIdentity_2
  rw [Fintype.card_sum] at hcard
  have hw' : E.FamImpl (G s) w' := by
    refine ⟨hτ.trans (mulLePow_3 hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (boundedDegree_2 Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← hmapImpl]
          exact listHeightLog
        · rw [← hmapImpl, map_one, ← hh, mul_inv_cancel₀ listHeightLog]
      | some l => exact algOfSize_4 (mulLePow_3 hG s) (hsize (.inl l))
  have hy' : E.FamImpl (G s) y :=
    ⟨hτ.trans (mulLePow_3 hG s), by omega, fun a => algOfSize_4 (mulLePow_3 hG s) (hsize (.inr a))⟩
  have hMulBound_25 : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (powBoundInProof_173 hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = subringInProof_59 N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom hflatImpl B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' inlInr.ne' hMulBound_25 hhom hflatImpl B' Unit q m hm
  exact key (localizationAwayMap K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => flatLocalization hy (hg i) c (hsmImpl i c)) B' q m
    ((powBoundInProof_173 hG (by norm_num : 2 ≤ 20) s).trans hm)

end Arithmetic.AbelianHeights.SizedThetaPresentations
