module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial Matrix Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra UniformCechExactness
open scoped Nat

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem sizeInProof_2 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : MatrixDerivationCondition g A) : MatrixDerivationCondition g' A :=
  ⟨hA.1.trans h, fun m i => boundedDegree h (hA.2 m i)⟩

theorem MatrixMvPolynomialExistsSmallData.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : MatrixMvPolynomialExistsSmallData w g ta tb D)
    (h : g ≤ g') : MatrixMvPolynomialExistsSmallData w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨sizeInProof_2 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.monomialMemK k).1, (hD.monomialMemK k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.hValueNonneg_20 l).1, (hD.hValueNonneg_20 l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem famElim_2 {E : FieldCharZeroCharZeroQuotData} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.FamImpl s y) (hw : E.FamImpl s w) : E.FamImpl (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, boundedDegree (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, boundedDegree (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def subringSubsetClosure (N : ℕ) (i : ι) : subringInProof_59 N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem aevalIdentity_573 (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (subringSubsetClosure w N) P : subringInProof_59 N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (subringSubsetClosure w N) (subringInProof_59 N w).subtype.toIntAlgHom) P

theorem isUnitInProof_76 (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : subringInProof_59 N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem keyMvPolynomial_10 (hN : N ≠ 0) : MvPolynomialAevalCondition_41 N (subringSubsetClosure w N) := by
  have key : ∀ b ∈ subringInProof_59 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [aevalIdentity_573, ← hP]; simp)⟩

end Away

theorem addLePow_148 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.valuationStrictBound_2 g).trans_le (hG.1 h)
  exact hG.mulLeMax (two_mul g ▸ hG.add_memInProof h h) h₁

theorem hmonoLeRfl (hkerImpl : MvPolynomialMatrixCondition_14) (hrel : MvPolynomialIsUnitCondition_3)
    (hcomp : MatrixMvPolynomialCondition_27) (hgen : SubmoduleMvPolynomialCondition_8) (existsSmall : MatrixMvPolynomialCondition_24)
    {G G' : ℕ → ℕ} (lamTop : ClosedConditionDimCondition 1 G G') (existsSmall_2 : MatrixMvPolynomialCondition_14 G) (hR : SpecialLinearGroupData G) :
    LinearOrderFamCondition_2 G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := lamTop.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.powLeSize (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.powLeEffectiveForm (x := x) (hy.2.1.trans (hG.bLePow _ _))
      (hG.powLeSize (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.powLeSize (by omega) le_rfl).trans (lamTop.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : subringInProof_59 N w) := fun h =>
    isUnitInProof_76 w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.powLeSize (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have hNu := isUnitInProof_76 w hN dvd_rfl
  have hB := keyMvPolynomial_10 w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.powBoundInProof_4 (hG.add_memInProof (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, hFamElim⟩ := hR E (s + s) _ _ (famElim_2 hy hw)
  obtain ⟨h, hh, hPowMemIdeal⟩ := hR E s _ w hw
  have hValuationSubringBound : 𝔞 = Ideal.span (Set.range fun j => specialiseImpl c (subringSubsetClosure w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (subringSubsetClosure w N) y f hB hNu
      (hunit ((hle hs₂ (by omega)).trans (hG.valuationStrictBound_2 _).le)) (fun j => (hf j).1) hFamElim
  obtain ⟨n, algebraMapIdentity_3, D, hD, germInProof_18⟩ := hgen c ι _ (subringSubsetClosure w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v hvImpl d l _ => by
      unfold mvPolynomialInProof_276
      split_ifs
      exacts [hhom _ (hvImpl l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.add_memInProof (hs₂.trans' (hG.valuationStrictBound_2 (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => boundedDegree (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, hValuationSubringBound,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, htwImpl, hdiff, hex, hP⟩ := existsSmall c (subringInProof_59 N w) (Fintype.card c)
    (fun j _ _ ta tb D => MatrixMvPolynomialExistsSmallData (subringSubsetClosure w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := hkerImpl G existsSmall_2 c ι _ _ N (G s)! (x j) a b (subringSubsetClosure w N) h A
        hB hNu (hunit ((hle hs₁ (by omega)).trans (hG.valuationStrictBound_2 _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [aevalIdentity_573]; exact (hh i).1),
          boundedDegree (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => hPowMemIdeal F (by
          rw [RingHom.mem_ker, ← aevalIdentity_573 w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, algebraMapIdentity_3, D', hD', hHDInProof⟩ := hgen c ι _ (subringSubsetClosure w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (specialiseImpl c (subringSubsetClosure w N))).mulVecLin) A'
        (fun l => ⟨(hD.hValueNonneg_20 l).1,
          (hD.hValueNonneg_20 l).2.trans (Int.ofNat_le.mpr (hG.valuationStrictBound_2 _).le)⟩)
        (fun v hvImpl d => hcomp c _ _ _ ta tb _ hD.homogeneous v hvImpl d) hA' hiff
      exact ⟨n, algebraMapIdentity_3, D', hD'.mono (addLePow_148 hG (hG.powBoundInProof_4 le_rfl)), hHDInProof⟩)
    1 n _ algebraMapIdentity_3 D (hD.mono (addLePow_148 hG le_rfl))
  refine addGt_92 _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, htwImpl, fun v => ?_⟩
    (fun j hj => explicitInequalities_10 (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).monomialMemK l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.valuationStrictBound_2 _).trans_le ((hG.powLeSize (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (germInProof_18 _).mpr ⟨_, rfl⟩ _ trivial
  · intro hvImpl
    obtain ⟨z, hz⟩ := (germInProof_18 (v ∘ Fin.cast h₀.symm)).mp fun k _ => hvImpl _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
