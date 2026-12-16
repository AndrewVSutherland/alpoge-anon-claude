module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic.V.EffectiveForm

def NaiveHeightLE (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def NatDegreeCoeffCondition_3 (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def FinrankDiscrCondition_3 (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def RationalDistHeightLE {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, NaiveHeightLE g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def OpensCondition (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def TotalDegreeCoeffCondition_2 (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def heightOneSpectrumValuation_11 (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrumValuation_12 (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem OpensCondition.mono {g g' : ℕ} {P : F[X]} (h : OpensCondition g P) (hg : g ≤ g') :
    OpensCondition g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem TotalDegreeCoeffCondition_2.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : TotalDegreeCoeffCondition_2 g P)
    (hg : g ≤ g') : TotalDegreeCoeffCondition_2 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem FinrankDiscrCondition_3.mono {g g' : ℕ} (h : FinrankDiscrCondition_3 g F) (hg : g ≤ g') : FinrankDiscrCondition_3 g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem NatDegreeCoeffCondition_3.mono {g g' : ℕ} {f : ℤ[X]} (h : NatDegreeCoeffCondition_3 g f) (hg : g ≤ g') :
    NatDegreeCoeffCondition_3 g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace NaiveHeightLE

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : NaiveHeightLE g a) (hg : g ≤ g') : NaiveHeightLE g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem heightIff : NaiveHeightLE g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, NaiveHeightLE]

theorem logBound_2 (h : NaiveHeightLE g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : NaiveHeightLE g a) (hb : NaiveHeightLE g' b) : NaiveHeightLE (g * g') (a * b) := by
  rw [heightIff] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : NaiveHeightLE g a) (hb : NaiveHeightLE g' b) : NaiveHeightLE (2 * g * g') (a + b) := by
  rw [heightIff] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem existsCharZeroIsAlgClosed (ha : NaiveHeightLE g a) : NaiveHeightLE g (-a) := by
  rwa [heightIff, Height.mulHeight₁_neg, ← heightIff]

theorem intermediateFieldGt (ha : NaiveHeightLE g a) (hb : NaiveHeightLE g' b) : NaiveHeightLE (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.existsCharZeroIsAlgClosed

theorem fderivIdentity (ha : NaiveHeightLE g a) : NaiveHeightLE g a⁻¹ := by
  rwa [heightIff, Height.mulHeight₁_inv, ← heightIff]

theorem evalLePow (ha : NaiveHeightLE g a) (hb : NaiveHeightLE g' b) : NaiveHeightLE (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.fderivIdentity

theorem pow (ha : NaiveHeightLE g a) (k : ℕ) : NaiveHeightLE (g ^ k) (a ^ k) := by
  rw [heightIff] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem heightIffHeight (ha : NaiveHeightLE g (a ^ 2)) : NaiveHeightLE g a := by
  rw [heightIff] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : NaiveHeightLE (n + 1) (n : ℚ) := by
  simp [NaiveHeightLE]

end NaiveHeightLE

theorem RationalDistHeightLE.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : RationalDistHeightLE g p q) (hg : g ≤ g') : RationalDistHeightLE g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem RationalDistHeightLE.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : RationalDistHeightLE g p q) : RationalDistHeightLE g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def boxSumStep (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def iterate99Pow (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem valuationCondition_10 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ValuationCondition (boxSumStep A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem addBound_745 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ boxSumStep A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem leCsInfLe (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ boxSumStep A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (addBound_745 A he hH hd hn)

def CastRingHomSeparableCondition_52 (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → NatDegreeCoeffCondition_3 g f → (f.map (Int.castRingHom ℚ)).Separable →
    IsAlgClosedCharZeroCondition (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def CastRingHomSeparableCondition_27 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → NatDegreeCoeffCondition_3 g f → (f.map (Int.castRingHom ℚ)).Separable →
    AevalNatDegreeCondition F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def CastRingHomSeparableCondition_25 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), NatDegreeCoeffCondition_3 g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem leRflNatDegree {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_11 C)
    (hG : ∀ b, boxSumStep C b ≤ G b) : CastRingHomSeparableCondition_52 G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (leCsInfLe C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem leRflNatDegree_2 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : CastRingHomSeparableCondition_9 F C) (hG : ∀ b, boxSumStep (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    CastRingHomSeparableCondition_27 F G g₀ := by
  intro g f _ hf hs x hx
  have := (leCsInfLe (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem addBoundLeRfl {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_4 A)
    (hG : ∀ b, boxSumStep A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : FinrankDiscrCondition_3 g₀ F) : CastRingHomSeparableCondition_27 F G g₀ := by
  intro g f hg hf hs x hx
  have := (addBound_745 A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem gcongrInProof_5 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : CastRingHomSeparableCondition_25 G := by
  intro g f hf hs a b hab hNeInProof
  refine (h f hs g g hf.2 a b hab hNeInProof).trans ?_
  gcongr
  exact hG g _ hf.1

end Corollaries.EffectiveNumberFieldBounds
