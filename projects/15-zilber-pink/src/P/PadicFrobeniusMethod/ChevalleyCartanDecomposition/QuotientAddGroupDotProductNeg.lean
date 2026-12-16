import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringDotProductNeg
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringFac
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : MatrixMvPolynomialCondition n R}
theorem valueEqZero_25 (s : List (Fin n)) : F H s (0 : MatrixMvPolynomialCondition n R) = 1 := by simp [F, oneIdentity_9]
theorem vNotMemMvPolynomial {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ mvPolynomialInProof_3 S ν k) : v ∉ mvPolynomialInProof_3 S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem filterIdentity_53 (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, oneIdentity_9, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem mapMatrixIdentity_12 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : MatrixMvPolynomialCondition n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrixIdentity_3 _ h i _)
variable (A) in
structure mvPowerSeries_2 (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem freeAlgebraLePow (A : Subring R) : ∃ ρ, mvPowerSeries_2 A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : TwoFamGenSymData H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ mvPolynomialInProof_3 Λ ν 0)
include γ nd hs
theorem aevalIdentity_5 (hy : ∀ i, i ∉ s → y i = 0) (hz0Impl : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν k → z i = 0) : ∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have smImpl : ∀ y : MatrixMvPolynomialCondition n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, singleIdentity_3]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν k → y i = 0) → (∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν k → z i = 0) → ∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.addMemSubmodule (addMemMvPolynomialMem Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.addMemSubmodule (addMemMvPolynomialMem Λ) h1 0 q
      rw [zero_add, valueEqZero_25] at d2 d3
      rw [smImpl y hy, e] at d1
      rw [smImpl z hz0Impl] at d3
      have mulLePow := subringInProof_39 (mulLeMax_3 (addMemMvPolynomialMem Λ) (γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.valueEqZero_7 (y := y - z) (by rw [subIdentity]; convert sub_mem (add_mem mulLePow d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (vNotMemMvPolynomial t)) i r).trans (hz i r)) hz
theorem valueEqZero_657 (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ mvPolynomialInProof_6 H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.submonoidEqOne (addMemMvPolynomialMem Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ mvPolynomialInProof_3 Λ μ 0, ∀ w ∈ mvPolynomialInProof_3 Λ μ 0, v + w ∈ mvPolynomialInProof_3 Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨b1Impl, b2Impl⟩, -⟩ := γ.centerInvariant (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ mvPolynomialInProof_3 Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((mvPolynomialIffSubmodule γ).1 hg).2 c d)⟩
  rw [filterIdentity_53 _ fun j _ c => b1Impl j fun d => by simp [((m j).1 d).2] at c] at b2Impl
  rw [(γ.centerInvariant (addMemMvPolynomialMem Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => b1Impl j fun d => c ((m j).1 d).1, b2Impl⟩]
  exact b1Impl i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : mvPowerSeries_2 A ρ)
include σ
theorem coeffEqIsLocalRing (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) : ∃ a : MatrixMvPolynomialCondition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ mvPolynomialInProof_6 H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : MatrixMvPolynomialCondition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ mvPolynomialInProof_6 H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.centerInvariant (addMemMvPolynomialMem Λ) nd hs ((mvPolynomialIffSubmodule γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨b1Impl, b2Impl⟩, -⟩ := γ.centerInvariant (addMemMvPolynomialMem Λ) nd hs (mul_mem (γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 a).1 (γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 fun i => ρ (a i) - a i).1)
      have := aevalIdentity_5 γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, b1Impl i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, b2Impl]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, b1Impl, fun i r => ?_, _, mul_mem v1 (lamMemPow (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        mvPolynomialMembership_7 (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← b2Impl, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem bEqA_2 (γ' : TwoFamGenSymData H A) (a1 : ∀ i, i ∉ s → a i = 0) (b1Impl : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (b2Impl : ∀ i, ρ (b i) = b i)
    (h : unpairPair H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, primrecGtUnpair⟩ := γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 a
  have p := mul_mem u1 (γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 b).1
  rw [e, ← mul_assoc, primrecGtUnpair, one_mul] at p
  obtain ⟨z, z1Impl, z2Impl, rfl⟩ := existsTwoCenterInvariant γ' nd hs (gMemMvPolynomial_4 γ γ' ((mvPolynomialIffSubmodule γ).2 p) (aMembership_3 γ'.two v1))
  have : ∀ k i, H.wt i ∉ mvPolynomialInProof_3 Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => z2Impl i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := aevalIdentity_5 γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, b1Impl i r]) z2Impl (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← b2Impl, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact z1Impl i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, valueEqZero_25, mul_one] at e
  exact (γ.centerInvariant (addMemMvPolynomialMem Λ) nd hs (γ.submonoidEqOne (addMemMvPolynomialMem Λ) h1 b).1).unique ⟨b1Impl, rfl⟩ ⟨a1, e⟩
end
theorem submoduleIdentity_78 (γ : TwoFamGenSymData H R) (ν) (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := mvPolynomialEqRange (H := H) {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', aEqZero_2, -, hs'⟩ := mvPolynomialEqRange (H := H) {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.centerInvariant (addMemMvPolynomialMem Λ) (nd.append aEqZero_2 fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((mvPolynomialIffSubmodule γ).1 hg)
  exact ⟨F H s a, lamMemPow fun i p => submonoidSubsetClosureMem_2 (vNeZero ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    lamMemPow fun i p => submonoidSubsetClosureMem_2 (vNeZero ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, subringPadicAlgCl H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := topInProof σ i
  have k1Impl := k i
  have k2Impl := k j
  rw [eqNegOfAddEqZeroRightNegDotProductEq f, eqNegOfAddEqZeroRightNegDotProductEq f] at k2Impl
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact baseElim σ i p q e
variable (ν) in
def addSubgroupLam : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem mapMatrixMemTop_2 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  submonoidClosureLe (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [mapMatrixIdentity_3 _ h2]; exact submonoidSubsetClosureMem_2 p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem mapMatrixMemSubmodule_2 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ submoduleInProof_7 H R Ψ) : φ.mapMatrix g ∈ submoduleInProof_7 H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : StdIsUnitSepKaData H R)
variable (H R Λ ν) in
def PrImpl : Submonoid (FlipCondition n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ submoduleInProof_7 H _ (addSubgroupLam ν)}
  one_mem' := ⟨one_mem _, mapMatrixMemSubmodule_2 _ (diagonalMemSubmodule_2 (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact mulMemSubmodule p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem StdIsUnitSepKaData.gMembership_31 (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ PrImpl H R Λ ν :=
  ⟨leSupRightGMembershipLe (gMembership_5 h fun i p q => (k i p q).1), mapMatrixMemSubmodule_2 _ (γ.toTwoFamGenSymData.submoduleBound_7 (C := addSubgroupLam ν) (fun i p q => (k i p q).2) h).2⟩
theorem StdIsUnitSepKaData.residueEqEvalGt (factorialBound : SubringIsUnitCondition H R Λ) (h : g ∈ PrImpl H R Λ ν) : ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (evalGt Λ (-ν)) ⊤, ∃ v' ∈ mvPolynomialInProof_6 H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := mulEqOne γ.toTwoFamGenSymData h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := factorialBound (-ν) g h.1 (isUnitLead_2 e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, primrecGtUnpair⟩ := invInv γ.toTwoFamGenSymData v2
  obtain ⟨m', p1, p2⟩ := mulEqOne γ.toTwoFamGenSymData m1
  have := mul_mem (mul_mem h (γ.gMembership_31 u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ PrImpl H R Λ ν from ⟨biSupMonoComapLe inf_le_left p1, mapMatrixMemSubmodule_2 _ (monotoneInProof_6 (gMemSubmodule p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (subalgebraIff.1 c).2)).le)⟩)
  rw [mul_assoc _ v', primrecGtUnpair, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : FlipCondition n (ResidueField R)) ∈ submoduleInProof_7 H _ (addSubgroupLam ν) := diagonalMemSubmodule_2 (zero_mem (addSubgroupLam ν)) _
  exact sub_eq_zero.1 (lBound ((mvPolynomialIffSubmodule (Λ := Λ) (ν := ν) (γ.map (residue R)).toTwoFamGenSymData).1 (mapMatrixMemTop_2 _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem StdIsUnitSepKaData.oneLeValuation {ι : Type} {r : ι → FlipCondition n R} (r1 : ∀ f, r f ∈ rangeFilter H Λ ⊤) (r2 : ∀ g ∈ rangeFilter H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ PrImpl H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ mvPolynomialInProof_3 Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.hasFDerivAtIdentity
  obtain ⟨μ, m1, prodEqMul⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : FlipCondition n R}, u ∈ U H ⊤ {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ PrImpl H R Λ ν := fun h => γ.gMembership_31 h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.rangeFilterEqMul_3 m1 m1.existsCharZeroIsAlgClosed (J := {y | y ∈ PrImpl H R Λ ν}) (one_mem (PrImpl H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ PrImpl H R Λ ν from c.elim (fun c => γ.gMembership_31 (submonoidSubsetClosureMem_2 (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := topInProof σ i
        have := prodEqMul k
        rw [eqNegOfAddEqZeroRightNegDotProductEq f, eqNegOfAddEqZeroRightNegDotProductEq f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨leSupRightMvPolynomialMem p q trivial, by
        rw [mapMatrixIdentity_3 _ γ.two, (residue_eq_zero_iff _).2 c, oneIdentity_9]; exact diagonalMemSubmodule_2 (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have a4Impl : t * y ∈ PrImpl H R Λ ν := mul_mem ⟨gMembership t1, mapMatrixMemSubmodule_2 _ (submoduleBound_15 (addSubgroupLam ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, c3Impl, ofNatCond⟩ := r1 f
  obtain ⟨μ', d1⟩ := evalIdentity_3 w.symm μ
  by_cases h : ∃ i, H.wt i ∈ mvPolynomialInProof_3 Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, b1Impl, b2Impl⟩ : ∃ y ∈ mvPolynomialInProof_6 H Λ ⊤ μ', u * r f = r f * y :=
      submonoidClosureLe (P := fun u => ∃ y ∈ mvPolynomialInProof_6 H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, e3Impl, e4⟩ := c2.pass γ.toTwoFamGenSymData c1 p q.1
        ⟨_, mvPolynomialMembership_7 (A := ⊤) e3Impl (by rw [e1, d1]; exact q.2) trivial, e4 a⟩) (fun a b ⟨y, y1Impl, y2⟩ ⟨z, z1Impl, z2Impl⟩ =>
          ⟨y * z, mul_mem y1Impl z1Impl, by rw [mul_assoc, z2Impl, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := submoduleIdentity_78 γ.toTwoFamGenSymData ν b1Impl
    exact ⟨μ', v, v1, _, mul_mem (lo v2) a4Impl, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, b2Impl]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := evalIdentity_3 w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have k1Impl : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.toTwoFamGenSymData c1 i
    rw [← d3, ← e]
    exact prodEqMul j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have k2Impl : ∀ v, ElimInrCondition_2 H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := topInProof σ i
    have q1Impl := e2 i q
    have q2Impl := k1Impl i p
    have q3Impl := k1Impl j (topMemRangeBound_2 e p)
    rw [eqNegOfAddEqZeroRightNegDotProductEq e, eqNegOfAddEqZeroRightNegDotProductEq e] at q3Impl
    rw [dotProduct_add] at q1Impl
    omega
  obtain rfl := σ.singleEndEq e1 (fun v p => (k2Impl v p).1) (fun v p => (k2Impl v p).2) c3Impl fun v => ofNatCond v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := submoduleIdentity_78 γ.toTwoFamGenSymData ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, mapMatrixMemSubmodule_2 _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ a4Impl), Or.inl (by simp only [mul_assoc])⟩
end

end PureShimura.ChevalleyGroups.Decompositions
