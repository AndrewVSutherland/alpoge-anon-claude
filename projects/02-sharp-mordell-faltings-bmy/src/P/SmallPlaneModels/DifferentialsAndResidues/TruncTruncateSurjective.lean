module
public import P.SmallPlaneModels.DifferentialsAndResidues.Trunc

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.TruncatedWittVectorCarrier
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem truncateSurjectiveEqZero : (truncateSurjective 0 : TruncatedWittVectorCarrier p R) = 0 :=
  uEqV (by simp) (by simp)

theorem addIdentity_399 (a b : R) : (truncateSurjective (a + b) : TruncatedWittVectorCarrier p R) = truncateSurjective a + truncateSurjective b :=
  uEqV (by simp) (by rw [coeffIdentity_50]; simp)

theorem eqNegIffAddEqZeroAddIdentityEq (a : R) : (truncateSurjective (-a) : TruncatedWittVectorCarrier p R) = -truncateSurjective a := by
  rw [eq_neg_iff_add_eq_zero, ← addIdentity_399, neg_add_cancel, truncateSurjectiveEqZero]

theorem iffCoeff {a : R} : (truncateSurjective a : TruncatedWittVectorCarrier p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg coeffInProof_5 h, fun h => h ▸ truncateSurjectiveEqZero⟩

theorem coeffIdentity_61 (u : TruncatedWittVectorCarrier p R) (a : R) : coeffInProof_5 (u + truncateSurjective a) = coeffInProof_5 u + a := by
  rw [coeffIdentity_50]; simp

theorem coeffIdentity_102 (u : TruncatedWittVectorCarrier p R) :
    coeffInProof_5 (-u) = -coeffInProof_5 u - depInProof_6 p (toFunCoeff u) (-toFunCoeff u) := by
  have h := coeffIdentity_50 u (-u)
  rw [add_neg_cancel, coeffEqZero_9, map_neg] at h
  linear_combination -h

theorem uEqCoeff_2 {u : TruncatedWittVectorCarrier p R} (h : toFunCoeff u = 0) : u = truncateSurjective (coeffInProof_5 u) :=
  uEqV (by simp [h]) (by simp)

theorem coeffEqU (u : TruncatedWittVectorCarrier p R) : lamWittVector (toFunCoeff u) + truncateSurjective (coeffInProof_5 u) = u :=
  uEqV (by simp) (by rw [coeffIdentity_61]; simp)

@[simp] theorem oneIdentity_228 : (lamWittVector 1 : TruncatedWittVectorCarrier p R) = 1 :=
  uEqV (by simp) (by simp)

theorem mulIdentity_1488 (a b : R) : (lamWittVector (a * b) : TruncatedWittVectorCarrier p R) = lamWittVector a * lamWittVector b :=
  uEqV (by simp) (by rw [coeffIdentity_111]; simp)

theorem powIdentity_1177 (a : R) (n : ℕ) : (lamWittVector (a ^ n) : TruncatedWittVectorCarrier p R) = lamWittVector a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mulIdentity_1488, ih, pow_succ]

theorem uIdentity_16 {u : TruncatedWittVectorCarrier p R} (h : coeffInProof_5 u = 0) : u = lamWittVector (toFunCoeff u) :=
  uEqV (by simp) (by simp [h])

theorem surjectiveTrunc : Function.Surjective (trunc : WittVector p R → TruncatedWittVectorCarrier p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem mulEqPow_17 (u : TruncatedWittVectorCarrier p R) (a : R) : u * truncateSurjective a = truncateSurjective (toFunCoeff u ^ p * a) :=
  uEqV (by simp) (by simp [coeffIdentity_48, zero_pow (Fact.out : p.Prime).ne_zero])

theorem mulEqZero_28 (a b : R) : (truncateSurjective a * truncateSurjective b : TruncatedWittVectorCarrier p R) = 0 := by
  rw [mulEqPow_17]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem addEqOne_34 (c : R) :
    (1 + truncateSurjective c : TruncatedWittVectorCarrier p R) * (1 - truncateSurjective c) = 1 := by
  calc (1 + truncateSurjective c : TruncatedWittVectorCarrier p R) * (1 - truncateSurjective c) = 1 - truncateSurjective c * truncateSurjective c := by ring
    _ = 1 := by rw [mulEqZero_28, sub_zero]

theorem isUnitIffAlgebraMap {u : TruncatedWittVectorCarrier p R} : IsUnit u ↔ IsUnit (toFunCoeff u) := by
  refine ⟨fun h => h.map toFunCoeff, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, toFunCoeff u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : toFunCoeff (u * lamWittVector b) = 1 := by simp [hb]
  have key : IsUnit (u * lamWittVector b) := by
    rw [← coeffEqU (u * lamWittVector b), h0, oneIdentity_228]
    exact IsUnit.of_mul_eq_one _ (addEqOne_34 _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def tagInProof (f : R →+* S) : TruncatedWittVectorCarrier p R →+* TruncatedWittVectorCarrier p S where
  toFun u := bombieriLangHeightsAbcStatement (f (toFunCoeff u)) (f (coeffInProof_5 u))
  map_one' := by exact uEqV (by simp) (by simp)
  map_mul' := by exact fun x y => uEqV (by simp) (by simp [coeffIdentity_111])
  map_zero' := by exact uEqV (by simp) (by simp)
  map_add' := by exact fun x y => uEqV (by simp) (by simp [coeffIdentity_50, depIdentity_10])

@[simp] theorem tagIdentity_6 (f : R →+* S) (u : TruncatedWittVectorCarrier p R) : toFunCoeff (tagInProof f u) = f (toFunCoeff u) :=
  aIdentity_59 _ _

@[simp] theorem coeffIdentity_41 (f : R →+* S) (u : TruncatedWittVectorCarrier p R) : coeffInProof_5 (tagInProof f u) = f (coeffInProof_5 u) :=
  coeffEqB _ _

@[simp] theorem tagIdentity_11 (f : R →+* S) (a : R) : tagInProof f (lamWittVector a : TruncatedWittVectorCarrier p R) = lamWittVector (f a) :=
  uEqV (by simp) (by simp)

@[simp] theorem tagIdentity_13 (f : R →+* S) (a : R) : tagInProof f (truncateSurjective a : TruncatedWittVectorCarrier p R) = truncateSurjective (f a) :=
  uEqV (by simp) (by simp)

theorem tagEqTrunc (f : R →+* S) (w : WittVector p R) : tagInProof f (trunc w) = trunc (WittVector.map f w) :=
  uEqV (by simp) (by simp)

theorem tagIdentity_7 (g : S →+* T) (f : R →+* S) :
    (tagInProof g : TruncatedWittVectorCarrier p S →+* TruncatedWittVectorCarrier p T).comp (tagInProof f) = tagInProof (g.comp f) :=
  RingHom.ext fun u => uEqV (by simp) (by simp)

theorem tagIdentity_10 (f : R →+* S) :
    (toFunCoeff : TruncatedWittVectorCarrier p S →+* S).comp (tagInProof f) = f.comp toFunCoeff :=
  RingHom.ext fun u => by simp

end Arithmetic.CurveReduction.TruncatedWittVectorCarrier
