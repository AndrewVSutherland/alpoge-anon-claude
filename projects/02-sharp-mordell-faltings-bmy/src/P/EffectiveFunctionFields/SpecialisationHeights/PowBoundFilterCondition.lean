import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Module Real Arithmetic.V.EffectiveForm TupleHeightInequality

private lemma boundedDegree_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree_8 h hb, he⟩

private lemma arithmeticCone_5 {n : ℕ} {X : submoduleInProof_4 n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.OrthonormalCondition g u) :
    X.OrthonormalCondition g' u :=
  ⟨fun l => algOfSize_4 h (hu.1 l), hu.2⟩

private lemma filterCondition_11 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.FilterCondition z e') : X.FilterCondition z e :=
  fun f hf => hz f (algOfSize_4 h hf)

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (mulLePow_3 hG) h b

private lemma oneBound_13 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma factorialEqOne_12 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := oneBound_13 v k.factorial
  have h2 := oneBound_13 v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have h0Impl : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma FieldPointAbsoluteValueStrictData.algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold FieldPointAbsoluteValueStrictData.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma algOfSizeENNReal {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {n : ℕ} (X : submoduleInProof_4 n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, AlgOfSize g X.τ (u l)) :
    AlgOfSize (G^[4] g) X.τ (eNNReal_2 X.D u) := by
  obtain ⟨phiInProof_4, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := mulLePow_3 hG
  have hNormLeX : ∀ a i, AlgOfSize (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have hfam : B.FamImpl (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show AlgOfSize (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (phiInProof_4 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (phiInProof_4 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : AlgOfSize (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) hfam (algOfSize_4 (hg g) (hu i))
    have h2 : AlgOfSize (G g) X.τ (u i)⁻¹ := (phiInProof_4 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (phiInProof_4 B (G (G g)) _ _ h1 (algOfSize_4 (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard hNormLeX

theorem powBoundFilterCondition : LiftCondition_148 := by
  intro hPL G G' hL hS hV hI hA modMonomialInProof s n m X b F E _ _ _ _ z v hO hm hz hvImpl hb
  have hG := hL.1
  have hitImpl : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (powBoundInProof_6 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.FilterCondition z (G^[k] s) := fun k hk => filterCondition_11 (hitImpl k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => factorialEqOne_12 v (hitImpl k hk) hvImpl
  obtain ⟨u₁, c₁, hu₁, hValuationIff, hcaseImpl, hineq⟩ := modMonomialInProof s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases hcaseImpl with ⟨rfl, hunit⟩ | hMulLeMulOfNonnegLeftIdentity_2
  swap
  · exact ⟨u₁, c₁, arithmeticCone_5 (hitImpl 1 (by norm_num)) hu₁, Or.inr hMulLeMulOfNonnegLeftIdentity_2, hineq⟩
  by_cases hallImpl : ∀ x, AlgOfSize (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, arithmeticCone_5 (hitImpl 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) hallImpl⟩, hineq⟩
  push Not at hallImpl
  obtain ⟨x, hx, hx1⟩ := hallImpl
  have hs : s ≤ G s := mulLePow_3 hG s
  have hBasisIdentity_2 : IndexMatrixCondition (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hHineq_2, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => algOfSize_4 hs (hw l), hHineq_2⟩
  obtain ⟨u', c, hu', hGenEqBy_3, hHsizeIdentity_3, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x hBasisIdentity_2 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (powBoundInProof_6 hG (by norm_num : 0 ≤ 2) s)
  have hAlgOfSizeEqHsize : AlgOfSize (G^[6] s) X.τ (eNNReal_2 X.D u') := by
    have := algOfSizeENNReal hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have hPowEqPowBound_54 : n ≤ G^[6] s := hn₂.trans (powBoundInProof_6 hG (by norm_num) s)
  have hAlgOfSizeEqPowBound : AlgOfSize (G^[6] s) X.τ c := algOfSize_4 (powBoundInProof_6 hG (by norm_num : 2 ≤ 6) s) hHsizeIdentity_3
  obtain ⟨-, hNeInProof, hclos⟩ := hV (G^[6] s) n X E z hPowEqPowBound_54 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have hzcImpl : z.val c ≠ 0 := (hNeInProof c hc0 hAlgOfSizeEqPowBound).1
  have hzw : z.val (eNNReal_2 X.D u') ≠ 0 := (hNeInProof _ hu'.2 hAlgOfSizeEqHsize).1
  have hmul : z.val (eNNReal_2 X.D u₁) = z.val c * z.val (eNNReal_2 X.D u') := by
    rw [hvol]
    exact z.algebraMapInProof_2 (hgen 6 (by norm_num) c hAlgOfSizeEqPowBound) (hgen 6 (by norm_num) _ hAlgOfSizeEqHsize)
  have hclImpl : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (hclos (Fin n) u₁ fun l => algOfSize_4 (powBoundInProof_6 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using hPowEqPowBound_54) c hGenEqBy_3 hAlgOfSizeEqPowBound
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) hclImpl
  obtain ⟨a, ha⟩ := hValuationIff _ hcF
  have hPlaceEqInr : 0 ≤ Place.normFinrank (.inr v : Place E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have hPlaceEqBy : Place.normNormFinrank (.inr v : Place E) (z.val ∘ u') ≤ Place.normFinrank (.inr v : Place E) := by
    unfold Place.normNormFinrank
    split_ifs
    · exact le_rfl
    · exact hPlaceEqInr
  have hch₁ : Place.normNormFinrank (.inr v : Place E) (z.val ∘ u₁) = 0 := by
    unfold Place.normNormFinrank
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + Place.normNormFinrank (.inr v : Place E) (z.val ∘ u'),
    arithmeticCone_5 (hitImpl 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact hzcImpl ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have hscImpl : X.logNormInProof z (.inr v) u₁ =
        X.logNormInProof z (.inr v) u' + (log (v (z.val c)) + Place.normNormFinrank (.inr v : Place E) (z.val ∘ u')) := by
      simp only [submoduleInProof_4.logNormInProof, hch₁, Place.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 hzcImpl) ((map_ne_zero v).2 hzw)]
      ring
    rw [← hscImpl]
    simpa using hineq

end Arithmetic.MilnorWood.Cone
