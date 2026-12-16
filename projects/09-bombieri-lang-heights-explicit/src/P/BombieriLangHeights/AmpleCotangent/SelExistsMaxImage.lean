import P.BombieriLangHeights.AmpleCotangent.ArithmeticCondition
import P.BombieriLangHeights.AmpleCotangent.HEvalDeg

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module
open AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory (mvPolynomialInProof_84 mvPolynomialInProof_145 mvPolynomialToSumCoordinateRing mvPolynomialIsHomogeneous_27 mvPolynomialIdentity_280)

namespace ArithmeticCondition_456

theorem mulIdentity_1070 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : l1InProof v (C c * p) = v c * l1InProof v p := by
  classical
  unfold l1InProof
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem mulIdentity_1407 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : supportCoeff_5 v (C c * p) = v c * supportCoeff_5 v p := by
  classical
  unfold supportCoeff_5
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem cardBound_296 {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem ampleCotangentLePow {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c yInProof_6 Bl : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ yInProof_6) (hl : ∀ p, f (l p) ≤ Bl) :
    f (AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.mvPolynomialInProof_145 ω l A B) * c ^ a ≤ yInProof_6 ^ a * Bl ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := cardBound_296 Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ Bl ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, Bl :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = Bl ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have hPowEqLeTrans_55 : 0 ≤ yInProof_6 ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.mvPolynomialInProof_145
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ yInProof_6 ^ a * Bl ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) hPowEqLeTrans_55

theorem sumEqRange {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (hVNonneg : 0 ≤ V'') (hM0Impl : 0 ≤ M)
    (hZImpl : 0 ≤ Z)
    (hpowImpl : V'' ^ q = D ^ (N * R) * V ^ q) (hZM : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg hVNonneg (pow_nonneg hZImpl _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg hZImpl _) hZM _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg hZImpl _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [hpowImpl, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg hM0Impl _)

end ArithmeticCondition_456

theorem selExistsMaxImage : ArithmeticCondition_456 := by
  intro hconstInProof selInProof_7 selInProof_9 iffInProof_3 localizationInProof frameInProof_98 selInProof_6 withTopInProof_4 selInProof_8 clsInProof_10 valuationCondition_92 isWeightedHomogeneous_33 F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ selImpl hq hτ hm hW hΛ hcardInProof_10 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have hZImpl : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have hLtOfLtOfLeIdentity_27 : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at hLtOfLtOfLeIdentity_27
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have arithmeticEffectiveForm_60 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, finsuppSingle_53, hdetImpl⟩ := localizationInProof F v τ q z y _ b hind hμ arithmeticEffectiveForm_60
  have hM0Impl : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (AmpleCotangent.matrixCons_2 z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at hdetImpl
  have hZM : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (hZImpl ▸ hLtOfLtOfLeIdentity_27.le) _)]
      exact ciSup_le fun I => hZImpl ▸ frameInProof_98 F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right hdetImpl (pow_nonneg (hZImpl ▸ hLtOfLtOfLeIdentity_27.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', hBaseChangeEqAdd⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have hsmImpl : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := finsuppSingle_53 j l
    subst hBaseChangeEqAdd
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have hYIdentity_5 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (hsmImpl j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨hSubalgebraIdentity_6, hWEqBy⟩ := selInProof_9 F ι τ Λ ρ s z q y G c b₀ hcardInProof_10 htan
  have hIsIntegralEqBy_9 := (selInProof_9 F ι τ Λ ρ s z q y G c b hcardInProof_10 htan).1
  rw [← hBaseChangeEqAdd] at hSubalgebraIdentity_6 hWEqBy hIsIntegralEqBy_9
  have hglue : ∀ i, C (z b) ^ (s.W + s.k) * aevalInProof_2 s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * aevalInProof_2 s z y'' b i := by
    intro i
    have h := congrArg (AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.subst G.transpose) (iffInProof_3 F ι τ Λ ρ s z q y hcardInProof_10 htan b₀ b i)
    rw [hSubalgebraIdentity_6 i, hIsIntegralEqBy_9 i]
    simpa only [AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have insertOnePoint : Z = v (z b) := hZImpl
  have hZ0 : 0 ≤ Z := hZImpl ▸ hLtOfLtOfLeIdentity_27.le
  have evalEqNatDegree : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (aevalInProof_2 s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (aevalInProof_2 s z y'' b i) := by
    intro f hf i
    have h := congrArg f (hglue i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have hcancelImpl : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [insertOnePoint]
    refine le_of_mul_le_mul_left ?_ (pow_pos hLtOfLtOfLeIdentity_27 s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have hLogHeightAeval : ∀ i, l1InProof v (aevalInProof_2 s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    hcancelImpl (evalEqNatDegree (l1InProof v) (fun p hx => ArithmeticCondition_456.mulIdentity_1070 v hx p) i)
      (valuationCondition_92 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ hsmImpl).1
  have hAevalBound_5 : IsNonarchimedean v → ∀ i, supportCoeff_5 v (aevalInProof_2 s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    hcancelImpl (evalEqNatDegree (supportCoeff_5 v) (fun p hx => ArithmeticCondition_456.mulIdentity_1407 v hx p) i)
      ((valuationCondition_92 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ hsmImpl).2 hna)
  have hLogBound_44 : ∀ p, l1InProof v (mvPolynomialInProof_84 z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    insertOnePoint ▸ (isWeightedHomogeneous_33 F v τ q z y'' b hmax hYIdentity_5 p).1
  have hLogHeightEqBy_4 : IsNonarchimedean v → ∀ p, supportCoeff_5 v (mvPolynomialInProof_84 z y'' p) ≤ Z ^ 2 := fun hna p =>
    insertOnePoint ▸ (isWeightedHomogeneous_33 F v τ q z y'' b hmax hYIdentity_5 p).2 hna
  have hProductEqLead : ∀ k, (mvPolynomialInProof_145 (aevalInProof_2 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).IsHomogeneous N :=
    fun k => mvPolynomialIsHomogeneous_27 _ _ (hconstInProof F τ Λ s z q y b₀) (selInProof_7 F τ q z y).1 _ _
  have he'' : (fun k => mvPolynomialInProof_145 (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'') (selImpl k).1 (selImpl k).2) =
      fun k => AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.subst G.transpose
        (mvPolynomialInProof_145 (aevalInProof_2 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2) := by
    funext k
    rw [← mvPolynomialIdentity_280]
    congr 1
    · funext x; exact hSubalgebraIdentity_6 x
    · funext x; exact hWEqBy x
  obtain ⟨hrank, hconj⟩ := selInProof_6 F q N
  have hV : v (matrixInProof_217 fun k => mvPolynomialInProof_145 (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'') (selImpl k).1 (selImpl k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ hProductEqLead, map_mul, mul_pow, ← map_pow, withTopInProof_4 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (ArithmeticCarrier_6 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (yInProof_6 Bl : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (matrixInProof_217 fun k => mvPolynomialInProof_145 (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'') (selImpl k).1 (selImpl k).2).det ≤
        ∏ k, f (mvPolynomialInProof_145 (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'') (selImpl k).1 (selImpl k).2) →
      (∀ i, f (aevalInProof_2 s z y'' b₀ i) * Z ^ s.k ≤ yInProof_6) → (∀ p, f (mvPolynomialInProof_84 z y'' p) ≤ Bl) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (yInProof_6 ^ a * Bl ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f yInProof_6 Bl rEqZero hmul hDetIdentity_16 hω hl
    have hfac := fun k => ArithmeticCondition_456.ampleCotangentLePow f rEqZero hmul (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'')
      (selImpl k).1 (selImpl k).2 (pow_nonneg hZ0 s.k) hω hl
    have hallImpl := ArithmeticCondition_456.cardBound_296 Finset.univ _ (fun k => rEqZero _)
      (pow_nonneg (pow_nonneg hZ0 s.k) a) hfac
    rw [hcard] at hallImpl
    have hB : v (matrixInProof_217 fun k => mvPolynomialInProof_145 (aevalInProof_2 s z y'' b₀) (mvPolynomialInProof_84 z y'') (selImpl k).1 (selImpl k).2).det *
        Z ^ (s.k * a * R) ≤ (yInProof_6 ^ a * Bl ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right hDetIdentity_16 (pow_nonneg (pow_nonneg (pow_nonneg hZ0 _) _) _)).trans hallImpl
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact ArithmeticCondition_456.sumEqRange q (s.k * a) N R (v.nonneg _) (v.nonneg _) hM0Impl hZ0 hV hZM hB
  have hRangeEqSumNonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ l1InProof v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have hISupNonnegIdentity : ∀ p : MvPolynomial (Fin q) F, 0 ≤ supportCoeff_5 v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (l1InProof v) _ _ hRangeEqSumNonneg (fun β t g => (clsInProof_10 F v (Fin q) β t g).1) (selInProof_8 F v q N _).1
      hLogHeightAeval hLogBound_44).trans (le_of_eq ?_), fun hna => (hbound (supportCoeff_5 v) _ _ hISupNonnegIdentity
      (fun β t g => (clsInProof_10 F v (Fin q) β t g).2 hna) ((selInProof_8 F v q N _).2 hna) (hAevalBound_5 hna) (hLogHeightEqBy_4 hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
