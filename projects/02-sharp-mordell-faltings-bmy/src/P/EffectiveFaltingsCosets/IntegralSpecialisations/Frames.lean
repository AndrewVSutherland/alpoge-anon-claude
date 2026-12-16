module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Coeff
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.AlgebraMapIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MvPolynomialEqAlgebraMap

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def sizeZMod (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (finsuppMembership θ lam y) :=
  valuationIdentity_4 S θ lam y j l / valuationIdentity_4 S θ lam y j b + ((ε : ℕ) : gen (finsuppMembership θ lam y))

theorem algebraMapMemGen_4 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (finsuppMembership θ lam y) :=
  sum_mem fun a _ => mul_mem (algebraMapMemGen_2 S θ lam y _)
    (IntegralCondition_2.aevalMemAdjoin (gen (finsuppMembership θ lam y)).toSubalgebra (algebraMapMembership S θ lam y hθ)
      (fun m => (div_mem (symMemGen S θ lam y _) (symMemGen S θ lam y _) : _ ∈ gen (finsuppMembership θ lam y))) _)

def genFinsuppMembership_3 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (finsuppMembership θ lam y) :=
  ⟨_, algebraMapMemGen_4 S θ lam y hθ j b i l⟩

def genFinsuppMembership_4 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (finsuppMembership θ lam y) :=
  ⟨algebraMap S.k C θ, algebraMapMembership S θ lam y hθ θ⟩

def genFinsuppMembership_2 (ia : Fin p × Fin S.ω.g) : gen (finsuppMembership θ lam y) :=
  ⟨algebraMap S.E C (lam ia), algebraMapMemGen_2 S θ lam y ia⟩

open Classical in
def encodeBound : Finset (gen (finsuppMembership θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => sizeZMod S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def genFinsuppMembership {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (u : Fin d → gen (finsuppMembership θ lam y)) : gen (finsuppMembership θ lam y) :=
  (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet u

open Classical in
def frames {d : ℕ} (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y)))) :
    Finset (Fin d → gen (finsuppMembership θ lam y)) :=
  (Fintype.piFinset fun _ => encodeBound S θ lam y).filter fun β => (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet β ≠ 0

open Classical in
def finrankEqLogHeight (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y)))) :
    Finset (gen (finsuppMembership θ lam y)) :=
  encodeBound S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      genFinsuppMembership_3 S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (finsuppMembership θ lam y)))⁻¹) ∪ {genFinsuppMembership_4 S θ lam y hθ} ∪
    (Finset.univ.image (genFinsuppMembership_2 S θ lam y)) ∪
    (frames S θ lam y aevalEqPolynomial).image (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet

def elimLam_2 {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : PointImpl (gen (finsuppMembership θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (genFinsuppMembership_4 S θ lam y hθ)) fun ia => z.val (genFinsuppMembership_2 S θ lam y ia)

def maxInProof_44 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem lamGtSizeZMod (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, sizeZMod S θ lam y j b l (ε l) ≠ 0) :
    adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J = ((n j : gen (finsuppMembership θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, genFinsuppMembership_3 S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else sizeZMod S θ lam y j b (τ i) (ε (τ i)))) *
        genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y)) → gen (finsuppMembership θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (valuationIdentity_4 S θ lam y j₀ l)
  have hn0Impl : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have derivationInProof_133 : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))),
      (∀ t : gen (finsuppMembership θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.value a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ hn0Impl]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, algebraMapLam_2, valuationIdentity_4, LogForms.value, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (finsuppMembership θ lam y) := fun l =>
    div_mem (symMemGen S θ lam y _) (symMemGen S θ lam y _)
  have hptImpl : ∀ l, (⟨_, hx l⟩ : gen (finsuppMembership θ lam y)) = valuationIdentity_4 S θ lam y j l / valuationIdentity_4 S θ lam y j b := fun l =>
    Subtype.ext (by simp [valuationIdentity_4])
  let ℓ : Fin (S.r + 1) → gen (finsuppMembership θ lam y) := fun l => sizeZMod S θ lam y j b l (ε l)
  let genFinsuppMembership_5 : Fin p → Fin (S.r + 1) → gen (finsuppMembership θ lam y) := fun i l =>
    genFinsuppMembership_3 S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (finsuppMembership θ lam y))⁻¹ * ∑ l, genFinsuppMembership_3 S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [CorollariesLogCotangentCondition.algebraMapIdentity_37 S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (finsuppMembership θ lam y)) hE h derivationInProof_133 j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have htermImpl : ∀ i (D : Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))) l,
      genFinsuppMembership_5 i l * (D (ℓ l) / ℓ l) = genFinsuppMembership_3 S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, sizeZMod, hε0 l hl, hptImpl]
      simp only [genFinsuppMembership_5, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, sizeZMod, hptImpl]
      simp only [genFinsuppMembership_5, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (finsuppMembership θ lam y))⁻¹ * ∑ l, genFinsuppMembership_5 i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (htermImpl i D l).symm)
  exact CorollariesLogCotangentCondition.matrixGtDet_2 aevalEqPolynomial h _ genFinsuppMembership_5 ℓ hh J

end Corollaries.LogCotangent.GPointConditionCondition
