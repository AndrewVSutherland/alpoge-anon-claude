import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldLogCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace UnivSupCondition_2

theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end UnivSupCondition_2

theorem subfieldInl (h₁ : PrimeCondition_18) (h₂ : PrimeSubmoduleDepCondition_2) (h₃ : PrimeWittVectorCondition_16)
    (h₄ : PrimeSubfieldCondition_18)
    (h₅ : PrimeCondition_12) (h₆ : PrimeGrpOverCondition) (h₇ : PrimeMvPolynomialCondition_11) : PrimeMvPolynomialCondition_20 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameElimInr (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : ι → ArithmeticAllDegreesFormCarrier_2 ι s) with hψ
  have hkkImpl : k ≤ k' := by omega
  have hd : (submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    have := (h₂ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p) 1 k' :=
    hd.trans (UnivSupCondition_2.depBound p _ _ _ (by exact_mod_cast hkkImpl))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (aevalIdentity p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p))
      (mvPolynomialInProof_129 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) := fun i =>
    h₇ p ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) κ (ArithmeticAllDegreesFormCarrier_3 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p))
        (mvPolynomialInProof_129 ρ u m i))
    hkkImpl hr
  have hmapImpl := h₁ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) κ (ArithmeticAllDegreesFormCarrier_3 κ s) Unit n k k' s ψ _ _ τ
      (elimInProof_28 τ) γ
    (fun j => γ j / 2) (fun j _ => grpOver p _ _ (X (u j)) ^ g j)
    (fun j _ => grpOver p _ _ (X (inrInl_11 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submoduleSubfield_6 p n k' (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ)
        (fun j => γ j / 2) s :=
      hmapImpl (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (ResidueGeometry.PrimeFieldClosure p) ι (ArithmeticAllDegreesFormCarrier_2 ι s) n Sum.inl τ (elimInProof_28 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [elimInProof_28]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (grpOver p _ _ (X (u j)) ^ g j) = grpOver p (fun _ : ArithmeticAllDegreesFormCarrier_2 ι s => n) (ResidueGeometry.PrimeFieldClosure p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : inrInl_11 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [inrInl_11, hj]
    rw [hb]
    refine h₄ p (ArithmeticAllDegreesFormCarrier_2 ι s) (ArithmeticAllDegreesFormCarrier_3 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvPolynomialInProof_129]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

private lemma xLeMul_3 {x t J L : ℝ} (hJImpl : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem arithmeticAllDegreesForm_19 : NumberFieldLogCondition_12 := by
  intro F _ _ ι s J z u τ U V hJImpl hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change varLocalHeight (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (U j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJImpl hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change varLocalHeight (V j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJImpl hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

namespace CharZeroCondition

variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

theorem valueEqZero_589 : varLocalHeight (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [varLocalHeight, h]

theorem renameEqZero_3 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem renameInl_3 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJImpl : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : TotalDegreeCoeffCondition k Q J P) :
    TotalDegreeCoeffCondition (arithmeticAllDegreesForm_12 k) Q' (2 * J) (rename (Sum.inl : ι → ArithmeticAllDegreesFormCarrier_2 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold arithmeticAllDegreesForm_12
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * varLocalHeight x ≤ J → (Q' : ℝ) * varLocalHeight x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * varLocalHeight x ≤ Q * varLocalHeight x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_7 x)
      linarith
    rcases renameEqZero_3 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valueEqZero_33]; linarith

theorem mvPolynomialIdentity_298 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have ecInProof_2 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, ecInProof_2, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end CharZeroCondition

open CharZeroCondition in
theorem renameInlMvPolynomial : NumberFieldMvPolynomialCondition_57 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJImpl hρ hm i
  rcases i with i | j
  · refine ⟨renameInl_3 hk hQ hJImpl (ρ i) (hρ i).1, ?_⟩
    simp only [mvPolynomialInProof_129, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvPolynomialInProof_129, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
    · simp only [mvPolynomialInProof_129, Sum.elim_inr]
      rcases mvPolynomialIdentity_298 (m j) (x := (Sum.inl (u j) : ArithmeticAllDegreesFormCarrier_2 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valueEqZero_589]; linarith
      · rw [h, valueEqZero_33]; linarith
    · simp [mvPolynomialInProof_129, elimInProof_25, (hm j).1]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open NumberField

private theorem arithmeticBound (a b : ℤ) : Arithmetic.intLogHeight (a * b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem normFinrankBound_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    normFinrank (x * y) ≤ normFinrank x + normFinrank y := by
  unfold normFinrank
  rw [map_mul, ← add_div]
  gcongr
  exact arithmeticBound _ _

private theorem normFinrankBound_4 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : normFinrank (∏ i ∈ t, f i) ≤ ∑ i ∈ t, normFinrank (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [normFinrank, Arithmetic.intLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (normFinrankBound_2 _ _).trans (add_le_add le_rfl ih)

private theorem powIdentity_391 (k : ℕ) : (arithmeticAllDegreesForm_12 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [arithmeticAllDegreesForm_12]

theorem mulNeZeroProdNeZeroIff_2 : NumberFieldLogCondition_11 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJImpl hL hXMemBound hM hMJ hm
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkInProof : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hCardLeG_3⟩ := hXMemBound j hj
    obtain ⟨-, hbal_2, differentiableOnEqExp, -⟩ := hm ⟨j, hj⟩
    have hptImpl : elimInProof_25 z U V (inrInl_11 u s j) = U ⟨j, hj⟩ := by simp [inrInl_11, hj, elimInProof_25]
    rw [hptImpl]
    refine ⟨?_, hbal_2, div_nonneg hγ zero_le_two, ?_⟩
    · unfold arithmeticAllDegreesForm_12
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (normFinrank (U ⟨j, hj⟩) / J) := by
        refine hCardLeG_3.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (normFinrank (U ⟨j, hj⟩) / (2 * J)) = g j * (normFinrank (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [powIdentity_391, h3]
      linarith
  · have hsum : ∑ j, normFinrank (m j) ≤ J := by
      calc ∑ j, normFinrank (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExp_3 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExp_3 F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0Impl : 0 ≤ Real.log (9 * finrankExp_3 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0Impl).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc normFinrank (M * ∏ j, m j) ≤ normFinrank M + ∑ j, normFinrank (m j) :=
          (normFinrankBound_2 _ _).trans (add_le_add le_rfl (normFinrankBound_4 _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J) := by
        rw [powIdentity_391]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1Impl) hJImpl.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1Impl) (sub_nonneg.2 hk1Impl)) hJImpl.le]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end
