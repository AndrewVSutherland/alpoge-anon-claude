import P.BombieriLangHeights.HeightTransferSites.LogLiftCondition
import P.BombieriLangHeights.HeightTransferSites.MvPolynomialDataCondition

namespace Arithmetic.LogarithmicHeights

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer Brody TwoTopTheory

variable {G G₁ G' : ℕ → ℕ}

def MvPolynomialDataCondition_6 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : Site M), Data g B e ![] → X.CardNatAbsCondition g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → AlgebraicIndependentSuccCondition X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem logBound_43 {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * count B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * count B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (oneLeLog_3 F)))

theorem dataInProof_9 {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : Data g B e ![])
    (h : g ≤ s) : Data s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, boundedDegree h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem countableEqEval {m₀ : ℕ → ℕ} (levels : CoeffCondition m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : ProjectiveHeights.LevelWith G) : MvPolynomialDataCondition_6 G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.dimBound
  have two : g + 2 ≤ G^[1] g := hG.addBound_4 g
  have vIdentity_2 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.WittVectorMvPolynomialCondition B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.topIdentity_11 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.powBoundInProof_4 (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.powBoundInProof_4 (hG.add_memInProof
    (hG.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.bLePow 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.powBoundInProof_4 le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (dataInProof_9 hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (exceptionalInProof ha) fun h => h.trans (logBound_43 ha hb)

theorem canonicalHeightsOneNeZero (hG : ValuationCondition G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (bGt : SizeCalculus.ModelCondition G) (algebraicIndependentGtIdeal : PrimeCharPCondition G G₁)
    (field : MvPolynomialDataCondition_6 G) : FamGenCondition G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := algebraicIndependentGtIdeal (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.powBoundInProof_4 (h₁.addBound_4 g))
  have top : s ≤ G₁^[2] g := (hG.bLePow 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → AlgebraicIndependentSuccCondition X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.powBoundInProof_4 (h₁.add_memInProof (top.trans
      (h₁.powLeSize le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.bLePow 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (dataInProof_9 hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (exceptionalInProof one h)).trans (logBound_43 (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := bGt.2.2.2.2.2.2.2.2.1 X.indepInProof_4 s _ X.x X.T ρ rfl hX (boundedDegree (by omega) hρ) h
  exact free ⟨H, H₀, boundedDegree one H₁, H₂ F y sp zero⟩

end Arithmetic.LogarithmicHeights
