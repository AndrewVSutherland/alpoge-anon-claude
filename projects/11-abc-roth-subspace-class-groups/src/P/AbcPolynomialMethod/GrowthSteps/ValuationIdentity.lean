import P.AbcPolynomialMethod.GrowthSteps.Tower

noncomputable section

namespace ExplicitBounds.AbcToolkit

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {γ Φ B : Type} {s : ℕ}

namespace ModelTowerConstantsCondition

def mvPolynomialInProof_162 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def mvPolynomialInProof_398 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def valuationEqSubring (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvPolynomialInProof_162 dl ^ a * (mvPolynomialInProof_398 false * mvPolynomialInProof_398 true) ^ (b + 1)

def polynomialMvPolynomial_4 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (mvPolynomialInProof_162 dl ^ (a - k) * mvPolynomialInProof_398 (!j) ^ (b + 1) * mvPolynomialInProof_398 j ^ ((b : ℤ) + 1 + z).toNat) * P

def polynomialMvPolynomial_41 (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map mvPolynomialInProof_162

def towerConstantsPolynomial (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (a b : ℕ) (κ : icc_4 Φ B s) :
    TowerConstantsImpl Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side 0 (polynomialMvPolynomial_41 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => polynomialMvPolynomial_4 𝓜.dl a b 2 κ.side 0 (polynomialMvPolynomial_41 𝓜 g * polynomialMvPolynomial_41 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => polynomialMvPolynomial_4 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side (-κ.e i) (polynomialMvPolynomial_41 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (polynomialMvPolynomial_41 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def polynomialMvPolynomial_45 (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (l D a b : ℕ) (κ : icc_4 Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  polynomialMvPolynomial_4 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (polynomialMvPolynomial_41 𝓜 (𝓜.primrecGtUnpair_2 κ.frame) ^ l * polynomialMvPolynomial_41 𝓜 κ.top ^ D)

def succMaxLe {φ : Type} [Fintype φ] (κ : φ → icc_4 Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def valuationIdentity_6 (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → icc_4 Φ B s)
    (l D : ℕ) : MvPolynomialPolynomialMonicRootData γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ where
  D := valuationEqSubring 𝓜.dl (l + D + 2) (succMaxLe κ)
  W := 𝓜.W.map mvPolynomialInProof_162
  z f := towerConstantsPolynomial 𝓜 (l + D + 2) (succMaxLe κ) (κ f)
  β f := polynomialMvPolynomial_45 𝓜 l D (l + D + 2) (succMaxLe κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem natAbsBound_18 {φ : Type} [Fintype φ] (κ : φ → icc_4 Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ succMaxLe κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem natAbsBound_6 {φ : Type} [Fintype φ] (κ : φ → icc_4 Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ succMaxLe κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (natAbsBound_18 κ f)

theorem leAddLeftSingleLeSumLe {φ : Type} [Fintype φ] (κ : φ → icc_4 Φ B s) (f : φ) :
    (κ f).N ≤ succMaxLe κ :=
  (Nat.le_add_left _ _).trans (natAbsBound_18 κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem mvPolynomialIdentity_329 (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvPolynomialInProof_13 c x (mvPolynomialInProof_162 q) = mvPolynomialInProof_13 c (x ∘ Sum.inl) q := by
  simp [mvPolynomialInProof_13, mvPolynomialInProof_162, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem mvPolynomialEqInr_5 (j : Bool) : mvPolynomialInProof_13 c x (mvPolynomialInProof_398 j) = x (.inr j) := by
  simp [mvPolynomialInProof_13, mvPolynomialInProof_398]

theorem derivationIdentity_27 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    mvPolynomialInProof_13 c x (valuationEqSubring dl a b) =
      mvPolynomialInProof_13 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [valuationEqSubring, mvPolynomialIdentity_329, mvPolynomialEqInr_5]

private theorem mulIdentity_1183 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    evalMvPolynomial c x Θ (P * P') = evalMvPolynomial c x Θ P * evalMvPolynomial c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem powIdentity_1185 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    evalMvPolynomial c x Θ (P ^ n) = evalMvPolynomial c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem mvPolynomialEqInl (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalMvPolynomial c x Θ (P.map mvPolynomialInProof_162) = evalMvPolynomial c (x ∘ Sum.inl) Θ P := by
  rw [evalMvPolynomial, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (mvPolynomialIdentity_329 c x))

variable {c x Θ}

private theorem mvPolynomialIdentity_443 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : evalMvPolynomial c x Θ P = mvPolynomialInProof_13 c (x ∘ Sum.inl) dl ^ k * w) :
    evalMvPolynomial c x Θ (polynomialMvPolynomial_4 dl a b k j z P) =
      mvPolynomialInProof_13 c x (valuationEqSubring dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [polynomialMvPolynomial_4, mulIdentity_1183, hP, evalMvPolynomial, Polynomial.eval₂_C, derivationIdentity_27]
  simp only [map_mul, map_pow, mvPolynomialIdentity_329, mvPolynomialEqInr_5, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) {v : Φ → S}
  (hvImpl : ∀ f, mvPolynomialInProof_13 c (x ∘ Sum.inl) 𝓜.dl * v f =
    evalMvPolynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
include hvImpl

private theorem mvPolynomialIdentity_450 (g : Φ) :
    evalMvPolynomial c x Θ (polynomialMvPolynomial_41 𝓜 g) = mvPolynomialInProof_13 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [polynomialMvPolynomial_41, mvPolynomialEqInl, hvImpl]

theorem derivationIdentity_17 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : icc_4 Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstantsImpl Φ s) :
    evalMvPolynomial c x Θ (towerConstantsPolynomial 𝓜 a b κ i) =
      mvPolynomialInProof_13 c x (valuationEqSubring 𝓜.dl a b) * κ.towerImpl 𝓜 v u i := by
  have hl := mvPolynomialIdentity_450 𝓜 hvImpl
  rcases i with (_ | g) | (_ | i) | i
  · exact (mvPolynomialIdentity_443 u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [icc_4.towerImpl])
  · exact (mvPolynomialIdentity_443 u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [mulIdentity_1183, hl, hl]; ring)).trans
      (by simp [icc_4.towerImpl])
  · exact (mvPolynomialIdentity_443 u hx _ _ _ 1 (by omega) (by omega)
      (by simp [evalMvPolynomial])).trans (by simp [icc_4.towerImpl])
  · exact mvPolynomialIdentity_443 u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact mvPolynomialIdentity_443 u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem derivationIdentity_15 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : icc_4 Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    evalMvPolynomial c x Θ (polynomialMvPolynomial_45 𝓜 l D a b κ) =
      mvPolynomialInProof_13 c x (valuationEqSubring 𝓜.dl a b) * κ.mvPolynomialInProof_4 𝓜 l D v u := by
  refine (mvPolynomialIdentity_443 u hx _ _ _ (v (𝓜.primrecGtUnpair_2 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [icc_4.mvPolynomialInProof_4, zpow_neg, inv_pow])
  rw [mulIdentity_1183, powIdentity_1185, powIdentity_1185,
    mvPolynomialIdentity_450 𝓜 hvImpl, mvPolynomialIdentity_450 𝓜 hvImpl]
  ring

end Eval

end ModelTowerConstantsCondition

open ModelTowerConstantsCondition in
theorem existsTowerConstantsPrime (γ Φ B : Type) (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → icc_4 Φ B s) (l D : ℕ) :
    ∃ 𝒜 : MvPolynomialPolynomialMonicRootData γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ,
      (∀ I, AevalConditionIsUnitCondition_3 𝓜 I → 𝒜.IsIntegralAlgebraMapCondition I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) Q R,
        (κ f).SubfieldWittVectorCondition 𝓜 l D p n c Q R → 𝒜.NumberFieldFormConditionCondition p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mvPolynomialInProof_13 c t 𝓜.dl ≠ 0 → evalMvPolynomial c t ϑ 𝓜.W = 0 →
        (∀ f, mvPolynomialInProof_13 c t 𝓜.dl * v f = evalMvPolynomial c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mvPolynomialInProof_13 c x 𝒜.D ≠ 0 ∧ evalMvPolynomial c x ϑ 𝒜.W = 0 ∧
          (∀ f i, evalMvPolynomial c x ϑ (𝒜.z f i) / mvPolynomialInProof_13 c x 𝒜.D =
            (κ f).towerImpl 𝓜 v u i) ∧
          ∀ f, evalMvPolynomial c x ϑ (𝒜.β f) / mvPolynomialInProof_13 c x 𝒜.D =
            (κ f).mvPolynomialInProof_4 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨valuationIdentity_6 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : mvPolynomialInProof_13 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change mvPolynomialInProof_13 c x (valuationEqSubring _ _ _) = 0
      rw [derivationIdentity_27, h, zero_pow (by omega), zero_mul]
    have hW' : evalMvPolynomial c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← mvPolynomialEqInl]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (mvPolynomialInProof_13 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        evalMvPolynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change evalMvPolynomial c x Θ (Polynomial.derivative (𝓜.W.map mvPolynomialInProof_162)) ≠ 0
    rw [Polynomial.derivative_map, mvPolynomialEqInl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hValuationEqOne : IsUnit (mvPolynomialInProof_13 c' x (valuationIdentity_6 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hIsUnitIdentity : IsUnit (mvPolynomialInProof_13 c' x (valuationEqSubring _ _ _)) := hValuationEqOne
    rw [derivationIdentity_27, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at hIsUnitIdentity
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hIsUnitIdentity
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * evalMvPolynomial c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvImpl : ∀ f, mvPolynomialInProof_13 c' (x ∘ Sum.inl) 𝓜.dl * v f =
        evalMvPolynomial c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).towerImpl 𝓜 v u := funext fun i => hValuationEqOne.mul_left_cancel <| (hZImpl i).trans <|
      derivationIdentity_17 𝓜 hvImpl u hx (κ f) (by omega) (natAbsBound_6 κ f) i
    have hβ' : β = (κ f).mvPolynomialInProof_4 𝓜 l D v u := hValuationEqOne.mul_left_cancel <| hβ.trans <|
      derivationIdentity_15 𝓜 hvImpl u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← mvPolynomialEqInl]) hvImpl
  · intro F _ c t ϑ v u hdl hW hvImpl x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, mvPolynomialInProof_13 c (x ∘ Sum.inl) 𝓜.dl * v f =
        evalMvPolynomial c (x ∘ Sum.inl) ϑ (𝓜.el f) := hvImpl
    have hD : mvPolynomialInProof_13 c x (valuationIdentity_6 𝓜 κ l D).D ≠ 0 := by
      change mvPolynomialInProof_13 c x (valuationEqSubring _ _ _) ≠ 0
      rw [derivationIdentity_27, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change evalMvPolynomial c x ϑ (𝓜.W.map mvPolynomialInProof_162) = 0
      rw [mvPolynomialEqInl]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_17 𝓜 hv' u hx (κ f) (by omega) (natAbsBound_6 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_15 𝓜 hv' u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)

end ExplicitBounds.AbcToolkit

end
