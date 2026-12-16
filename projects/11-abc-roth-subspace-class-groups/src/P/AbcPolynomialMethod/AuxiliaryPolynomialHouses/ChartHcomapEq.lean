import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.SubfieldMemSubmoduleSubfield

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic BinaryAevalXLeftTheory

private theorem existsPrimeCharP (naturalInProof_51 : PrimeCharPCondition_106) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (subringMvPolynomial_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : idealMvPowerSeries K fun _ : Fin N => explicitBounds_10 N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleDep_2 p _ K 1 γ ∧ γ ≤
        explicitBounds_27 N q d t ∧ ∀ f i,
      ev K _ (wittVectorAevalIdentity p K (explicitBounds_10 N q t) N (subringMvPolynomial_2 f)) P₀ ∈ submoduleDep_3 p _ K (valuationLtOne_2 {i})
          ((kappa9 N q t + 1) * explicitBounds_8 N q d t) := by
  have hT0Impl : (0 : ℝ) ≤ explicitBounds_8 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ explicitBounds_10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ matrixZModEqProd N q t := Nat.cast_nonneg _
  have hAddEqUnfold : (4 * explicitBounds_10 N q t + 4) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1) ≤ explicitBounds_8 N q d t := by
    unfold explicitBounds_8; omega
  have hTm : ((4 * explicitBounds_10 N q t + 4) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1) : ℝ) ≤ explicitBounds_8 N q d t := by
    exact_mod_cast hAddEqUnfold
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ explicitBounds_73 N t := by unfold explicitBounds_73; nlinarith
  have hm : explicitBounds_10 N q t + 1 = explicitBounds_73 N t ^ 2 * (2 * kappa6 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold kappa6; omega))
  have hAlgebraMapIdentity_10 : (16 : ℝ) ≤ explicitBounds_73 N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / explicitBounds_73 N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have hAlgebraMapNeZero : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (explicitBounds_10 N q t + 1) * (1 - 1 / explicitBounds_73 N t) * θ =
      (kappa9 N q t + 1) * explicitBounds_8 N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have hSumEqBy_6 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ matrixZModEqProd N q t := by
      have : 48 * N ≤ matrixZModEqProd N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ matrixZModEqProd N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (explicitBounds_10 N q t + 1 : ℝ) * (1 - 1 / explicitBounds_73 N t) by positivity)
    calc _ ≤ (explicitBounds_10 N q t + 1 : ℝ) * 1 * ((4 * explicitBounds_10 N q t + 4) * (matrixZModEqProd N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg hAlgebraMapNeZero hT0Impl, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := naturalInProof_51 p K N q (kappa6 N q) (explicitBounds_73 N t) (explicitBounds_10 N q t) θ subringMvPolynomial_2
      (by omega) hb hX hm hSumEqBy_6
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ kappa8 N q := by unfold kappa8 kappa7; omega
  have key : (kappa9 N q t + 1) * (explicitBounds_73 N t + 2) + (kappa9 N q t + kappa8 N q) ≤
      (kappa9 N q t + kappa8 N q) * explicitBounds_73 N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [kappa9, explicitBounds_73, mul_assoc 64, mul_right_comm _ (kappa8 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (kappa8 N q) y2, hs]
  have keyImpl : ((kappa9 N q t : ℝ) + 1) * (1 + 2 / explicitBounds_73 N t) ≤
      (1 - 1 / explicitBounds_73 N t) * (kappa9 N q t + kappa8 N q) := by
    have : ((kappa9 N q t : ℝ) + 1) * (explicitBounds_73 N t + 2) + (kappa9 N q t + kappa8 N q) ≤
        (kappa9 N q t + kappa8 N q) * explicitBounds_73 N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < explicitBounds_73 N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / explicitBounds_73 N t) * ((explicitBounds_10 N q t + 1) * (1 - 1 / explicitBounds_73 N t) * θ) := by ring
    _ = N * explicitBounds_8 N q d t * ((kappa9 N q t + 1) * (1 + 2 / explicitBounds_73 N t)) := by rw [hθ]; ring
    _ ≤ N * explicitBounds_8 N q d t * ((1 - 1 / explicitBounds_73 N t) * (kappa9 N q t + kappa8 N q)) :=
        mul_le_mul_of_nonneg_left keyImpl (by positivity)
    _ = _ := by simp only [explicitBounds_27]; push_cast; ring

theorem chartHcomapEq : ExplicitBoundsCondition_30 := by
  intro naturalInProof_51 chartImpl hcomapEq hprimInProof_4 integerInProof_17 modelCondition_11 hDiv
  intro N q d t u hN hd p _ hp R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetImpl c h' hc hh'
  classical
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, hOnePointDistinct_2, finrankEqProd, hNormAddLe⟩ := arithmeticRothBound (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have hT0Impl : (0 : ℝ) ≤ explicitBounds_8 N q d t := Nat.cast_nonneg _
  have hAddEqUnfold : (4 * explicitBounds_10 N q t + 4) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1) ≤ explicitBounds_8 N q d t := by
    unfold explicitBounds_8; omega
  have hcoordEach_2 : (4 * explicitBounds_10 N q t + 4 : ℝ) ≤ explicitBounds_8 N q d t := by
    have h1 : 4 * explicitBounds_10 N q t + 4 ≤ (4 * explicitBounds_10 N q t + 4) * ((explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hAddEqUnfold
  choose P0 γ hEvalNeMapZero hMvPolynomialOptionEquivPolynomialAdjoin hds depInProof_158 using fun i : Fin d =>
    existsPrimeCharP naturalInProof_51 d t hN p (ResidueGeometry.PrimeFieldClosure p) (matrixWittVector_2 p N q d σ B i)
  have hByIdentity_12 : ∀ I : ProjectiveVarietiesCondition fun _ : Fin N => explicitBounds_10 N q t + 1, 0 ≤ asIdealEqP p 1 I :=
    fun I => degreeNonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : ProjectiveVarietiesCondition fun _ : Fin N => explicitBounds_10 N q t + 1), asIdealEqP p 1 I ≤
      4 * (explicitBounds_10 N q t : ℝ) + 3 → ∀ j,
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
          (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N (matrixWittVector_2 p N q d σ B i f))
          (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈ submoduleDep_3 p (fun _ : Fin N => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (valuationLtOne_2 {j})
        (kappa9 N q t * explicitBounds_8 N q d t + 1) := by
    intro i f I hI j
    exact qMemDep_4 (hcomapEq p (ResidueGeometry.PrimeFieldClosure p) N _ _ (P0 i) _ _ (detNeZero_27 σ B i f (hdetImpl i f))
        (depInProof_158 i f) I hI j) (by linarith)
  have hElimIdentity_3 : ∀ i (I : ProjectiveVarietiesCondition fun _ : Fin N => explicitBounds_10 N q t + 1)
      (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      asIdealEqP p 1 I ≤ 4 * (explicitBounds_10 N q t : ℝ) + 3 →
      (∃ R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1,
          R' ∈ submoduleDep p _ _ 1 (explicitBounds_35 N q d t) ∧
        R' ∈ submoduleDep p _ _ (fun x => inlInr_25 N q d t c h' x.1) (explicitBounds_19 N q d t u h' 0 / d) ∧
        subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) - R' ∈ submoduleInProof_15 p
            (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t)) ∧
      subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.existsMatrixTrace, i)) ^ explicitBounds_8 N q d t} ⊔
            submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t) ∧
      subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈
        submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
                (explicitBounds_8 N q d t + (explicitBounds_27 N q d t : ℝ)) := by
    intro i I a hI
    have hEqImpl := depMembership_10 I (hMvPolynomialOptionEquivPolynomialAdjoin i)
    have hγ' : γ i - asIdealEqP p 1 I ≤ explicitBounds_27 N q d t := by linarith [hds i, hByIdentity_12 I]
    exact ⟨modelCondition_11 N q d t u hN hd p hp R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hdetImpl c h' hc hh' i a _ _ hEqImpl hγ'
        (fun f j => qMemDep_4 (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv chartImpl hcomapEq N q d t u hN hd p hp R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM hdetImpl i a _ _ hEqImpl hγ'
        (fun f j => hframe i f I hI j),
      qMemDep_2 (subfieldMemSubmoduleDep_19 i a hEqImpl) (by linarith [hByIdentity_12 I])⟩
  choose R' hR1 hR2Impl hR3 using fun i I a hI => (hElimIdentity_3 i I a hI).1
  have hk1' : (d : ℝ) * explicitBounds_35 N q d t ≤ primeWittVector N q d t u := by exact_mod_cast n1
  have hMapMulIdentity_2 : (d : ℝ) * (explicitBounds_8 N q d t + explicitBounds_35 N q d t) ≤ primeWittVector N q d t u := by exact_mod_cast n2Impl
  have hstepImpl : ∀ ch : Fin d → (ProjectiveVarietiesCondition (fun _ : Fin N => explicitBounds_10 N q t + 1) ×
      (Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))),
      (∀ i, asIdealEqP p 1 (ch i).1 ≤ 4 * (explicitBounds_10 N q t : ℝ) + 3) →
      ∏ i, subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i (ch i).2 (D p (ResidueGeometry.PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p)
              (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
              (d * (explicitBounds_8 N q d t + (explicitBounds_27 N q d t : ℝ) + explicitBounds_35 N q d t)) := by
    intro ch hch
    exact prodMemSubmoduleSubfield hd σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c h' (Nat.cast_nonneg _) hk1' hMapMulIdentity_2 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hR2Impl _ _ _ _)
      (fun i => hR3 _ _ _ _) (fun i => (hElimIdentity_3 i _ _ (hch i)).2.1)
          (fun i => (hElimIdentity_3 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((InrCarrier.y x.1 x.2 : InrCarrier N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [InrCarrier.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hkeyImpl⟩ := mvPolynomialMemSubmoduleDep (p := p)
      (dep := (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) (K := (ResidueGeometry.PrimeFieldClosure p))
          (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p)
              (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)))
    (fun ch : ProjectiveVarietiesCondition (fun _ : Fin N => explicitBounds_10 N q t + 1) × (Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) =>
      asIdealEqP p 1 ch.1 ≤ 4 * (explicitBounds_10 N q t : ℝ) + 3)
    (fun i => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t)
    (fun i ch => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
        (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i ch.2)
      (D p (ResidueGeometry.PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ explicitBounds_25 N q d t})
    (fun i h => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
            mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] h))
    (δ₀ := d * (explicitBounds_8 N q d t + (explicitBounds_27 N q d t : ℝ) + explicitBounds_35 N q d t))
        (b := explicitBounds_38 N (explicitBounds_10 N q t) (explicitBounds_27 N q d t))
    (fun ch hch => hstepImpl ch hch)
        ⟨(0, 0), by
            simp only [asIdealEqP, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i nonUnitalSubalgebra hNN => by
      obtain ⟨hb, hSubfield_6, complexInProof_10, tendstoInProof_16, hMulEqLeMulOfOneLeLeft_4, hbmImpl⟩ :=
          hprimInProof_4 p (ResidueGeometry.PrimeFieldClosure p) (InrCarrier N q d × Fin d) N (explicitBounds_10 N q t)
        (explicitBounds_27 N q d t) (fun b j => ((InrCarrier.y b j : InrCarrier N q d), i)) hN (hinj i)
        (lt_of_le_of_lt hOnePointDistinct_2 hp) (P0 i) (γ i) (hEvalNeMapZero i) (hMvPolynomialOptionEquivPolynomialAdjoin i) (hds i) nonUnitalSubalgebra
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨complexInProof_10, hSubfield_6, tendstoInProof_16, hMulEqLeMulOfOneLeLeft_4⟩, hbmImpl⟩)
  choose δ hMinLeRightIdentity hPowEqLeSelfPow_2 using fun i => (hG i).2
  refine ⟨fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i), δ,
    fun i => ⟨mvPolynomialNeZero_8 _ (hG i).1, mvPolynomialIsHomogeneous_5 _ (hMinLeRightIdentity i), hPowEqLeSelfPow_2 i⟩, ?_⟩
  have key := subfieldMemSubmoduleSubfield hN σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c h' integerInProof_17 hNormAddLe h δ hMinLeRightIdentity hPowEqLeSelfPow_2 hkeyImpl
  refine xMemDep _ key ?_
  have hn3 : ((d * (explicitBounds_8 N q d t + explicitBounds_27 N q d t + explicitBounds_35 N q d t) + d * explicitBounds_38 N (explicitBounds_10 N q t)
      (explicitBounds_27 N q d t) +
      d * explicitBounds_25 N q d t : ℕ) : ℝ) ≤ explicitBounds_46 N q d t u := by exact_mod_cast toNNRealSubmodule
  have hLeTransIdentity : ((d * ((N + 1) * explicitBounds_25 N q d t) + d * (explicitBounds_8 N q d t + explicitBounds_25 N q d t) : ℕ) : ℝ) ≤
      explicitBounds_46 N q d t u := by
    exact_mod_cast powBoundInProof_3
  push_cast at hn3 hLeTransIdentity
  exact max_le (by linarith) (by linarith)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
