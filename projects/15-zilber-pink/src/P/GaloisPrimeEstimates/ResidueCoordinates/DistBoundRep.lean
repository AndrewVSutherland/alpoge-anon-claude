module
public import P.GaloisPrimeEstimates.ResidueCoordinates.IdealQuotientCondition

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace ZeroFreeHalfPlane.Field
namespace EquivFunApplyExtElemTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def mvPolynomialInProof_295 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : expIdentity D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lieLeNorm b x), elimInProof_10 Ω x)

def repInProof_4 (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def equivFunInProof (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def distBound_6 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  equivFunInProof b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (equivFunInProof b Ω r.2))

def toNatInProof_4 {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def repInProof_5 {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def distBoundRep (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : expIdentity D q) : 𝓞 L :=
  repInProof_4 π (lieLeNorm b x - distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω x))

namespace EquivFunApplyExtElemTheory_2

theorem mulEqW_4 {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : repInProof_4 π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold repInProof_4
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem reprIdentity_8 (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem tIdentity_19 {MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero MvPolynomialIsHomogeneousCondition_2] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (hvImpl : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < MvPolynomialIsHomogeneousCondition_2) : lieLeNorm b (expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 v) = v := by
  apply b.ext_elem
  intro j
  rw [reprIdentity]
  show (((b.repr v j : ℤ) : ZMod MvPolynomialIsHomogeneousCondition_2).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (hvImpl j).1 (hvImpl j).2

theorem mulLeRepr (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (repInProof_8 : ∀ r, univSup_2 b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (distBound_6 b 𝔫 rep Ω r) j ∧
      b.repr (distBound_6 b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (distBound_6 b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (equivFunInProof b Ω r.2))) j := by
    unfold distBound_6
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold equivFunInProof
    rw [reprIdentity_8]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (equivFunInProof b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (equivFunInProof b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (repInProof_8 _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (equivFunInProof b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end EquivFunApplyExtElemTheory_2

theorem mvPolynomialEqFamBox (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (hIdealBound : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (repInProof_8 : ∀ r, univSup_2 b (rep r) ≤ t) {Ω : ℕ} (mvPowerSeriesPderiv : 1 ≤ Ω) {q MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero q] [NeZero MvPolynomialIsHomogeneousCondition_2]
    (x : expIdentity D q) (y : expIdentity D MvPolynomialIsHomogeneousCondition_2) (hw : lieLeNorm b (x - expIdentity_2 b q (π * lieLeNorm b y)) = reprInProof_4 b π x y) :
    repInProof_5 (mvPolynomialInProof_295 b 𝔫 Ω (x - expIdentity_2 b q (π * lieLeNorm b y))) = famBox_2 b π 𝔫 Ω x y ∧
      toNatInProof_4 (famBox_2 b π 𝔫 Ω x y) = mvPolynomialInProof_295 b 𝔫 Ω (x - expIdentity_2 b q (π * lieLeNorm b y)) ∧
      y + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (distBoundRep b 𝔫 rep Ω π (x - expIdentity_2 b q (π * lieLeNorm b y))) =
        expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (repInProof_4 π (lieLeNorm b x - distBound_6 b 𝔫 rep Ω (toNatInProof_4 (famBox_2 b π 𝔫 Ω x y)))) ∧
      (IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y) →
        expIdentity_2 b q (distBound_6 b 𝔫 rep Ω (toNatInProof_4 (famBox_2 b π 𝔫 Ω x y)) +
          π * lieLeNorm b (expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (repInProof_4 π (lieLeNorm b x - distBound_6 b 𝔫 rep Ω (toNatInProof_4 (famBox_2 b π 𝔫 Ω x y)))))) = x) := by
  set X := x - expIdentity_2 b q (π * lieLeNorm b y)
  have hValueEqZero_22 : lieLeNorm b X = reprInProof_4 b π x y := hw
  have hReprEqReprIdentity : ∀ j, b.repr (reprInProof_4 b π x y) j = ((X j).val : ℤ) := fun j => by rw [← hValueEqZero_22, reprIdentity]
  have h1 : repInProof_5 (mvPolynomialInProof_295 b 𝔫 Ω X) = famBox_2 b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (reprInProof_4 b π x y) j / Ω
      rw [hReprEqReprIdentity j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (lieLeNorm b X) = Ideal.Quotient.mk 𝔫 (reprInProof_4 b π x y)
      rw [hValueEqZero_22]
  have h2 : toNatInProof_4 (famBox_2 b π 𝔫 Ω x y) = mvPolynomialInProof_295 b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have hcrImpl : Ideal.Quotient.mk 𝔫 (distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (lieLeNorm b X) := by
    simp only [distBound_6, mvPolynomialInProof_295, map_add, hrep]
    abel
  have hdvd : lieLeNorm b X - distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X) ∈ Ideal.span {π} :=
    hIdealBound (Ideal.Quotient.eq.mp hcrImpl.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : distBoundRep b 𝔫 rep Ω π X = w := by
    show repInProof_4 π (lieLeNorm b X - distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X)) = w
    rw [hw', EquivFunApplyExtElemTheory_2.mulEqW_4 hπ]
  have hx : lieLeNorm b x - distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X) = π * (w + lieLeNorm b y) := by
    rw [mul_add, ← hw', hValueEqZero_22]
    simp only [reprInProof_4]
    ring
  have hx' : distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X) + π * (w + lieLeNorm b y) = lieLeNorm b x := by
    rw [← hx]
    ring
  have hD : repInProof_4 π (lieLeNorm b x - distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X)) = w + lieLeNorm b y := by
    rw [hx, EquivFunApplyExtElemTheory_2.mulEqW_4 hπ]
  have hcell : ∀ j, (Ω : ℤ) * (famBox_2 b π 𝔫 Ω x y).1 j - t ≤ b.repr (distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X)) j ∧
      b.repr (distBound_6 b 𝔫 rep Ω (mvPolynomialInProof_295 b 𝔫 Ω X)) j < (Ω : ℤ) * (famBox_2 b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (famBox_2 b π 𝔫 Ω x y).1 j = (((mvPolynomialInProof_295 b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (reprInProof_4 b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [hReprEqReprIdentity j]
      norm_cast
    have hn := EquivFunApplyExtElemTheory_2.mulLeRepr b 𝔫 repInProof_8 Ω (mvPolynomialInProof_295 b 𝔫 Ω X) j
    have isSymmInProof_34 : (1 : ℤ) ≤ Ω := by exact_mod_cast mvPowerSeriesPderiv
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, expIdentityIdentity, zModIdentity_2, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, EquivFunApplyExtElemTheory_2.tIdentity_19 b _ hmem, hx', zModIdentity_2]

end EquivFunApplyExtElemTheory
end ZeroFreeHalfPlane.Field
