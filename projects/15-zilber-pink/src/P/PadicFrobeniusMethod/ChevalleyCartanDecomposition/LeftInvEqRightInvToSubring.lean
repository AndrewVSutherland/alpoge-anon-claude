import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Restrict
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : FlipCondition n R} {ϖ : Rˣ}
variable (H R) in
structure TopSubringTopEquivLeftInvEqRightData : Prop where
  x : StdIsUnitSepData H R
  d : StdIsUnitSepKaData H R
theorem TopSubringTopEquivLeftInvEqRightData.map (γ : TopSubringTopEquivLeftInvEqRightData H R) {R' : Type} [CommRing R'] (φ : R →+* R') : TopSubringTopEquivLeftInvEqRightData H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem TopSubringTopEquivLeftInvEqRightData.top (γ : TopSubringTopEquivLeftInvEqRightData H R) : TopSubringTopEquivLeftInvEqRightData H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem gMemTop_4 (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := coeffIff.1 h; e ▸ logBoundMemSubring u
theorem oneIdentity_29 : H.finrankEqSubmodule 0 ϖ = 1 := by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]
theorem mulEqOne_24 (ν) (ϖ : Rˣ) : H.finrankEqSubmodule (-ν) ϖ * H.finrankEqSubmodule ν ϖ = 1 := mul_eq_one_comm.1 (powIdentity_13 ν ϖ)
theorem mulEqPow_8 (a b : Fin l → ℤ) (g : FlipCondition n R) (i j) :
    (H.finrankEqSubmodule a ϖ * g * H.finrankEqSubmodule b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem mulMemTop_3 {Ψ} (h : g ∈ U H ⊤ Ψ) : H.finrankEqSubmodule (-ν) ϖ * g * H.finrankEqSubmodule ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := mulIdentity_81 (subringMembership_5 (-ν) ϖ) h
  rwa [b, mul_assoc, mulEqOne_24, mul_one]
theorem toPIdentity (δ : StdIsUnitSepKaData H R) {u s u' a t a' : FlipCondition n R} (h1 : u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ)) (hm : MvPolynomialIsHomogeneousCondition H.L s)
    (h0 : s * diagonalFMembership H R 0 = diagonalFMembership H R 0 * s * diagonalFMembership H R 0) (h3 : u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (k1Impl : a ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ)) (k2Impl : t ∈ T H ⊤)
    (k3 : a' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, b1Impl, b2Impl⟩ := invInv δ.toTwoFamGenSymData k1Impl
  obtain ⟨c, c1, c2⟩ := invInv δ.toTwoFamGenSymData h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 b2Impl, one_mul, mul_assoc]
  obtain rfl := δ.statement_eq_proof_type hm h0 (Decompositions.gMembership (Λ := Λ) k2Impl) (reflInProof k2Impl) (mul_mem b1Impl h1) (mul_mem k3 c1) f
  obtain ⟨y, y1Impl, y2⟩ := mulIdentity_81 k2Impl (mul_mem k3 c1)
  have us : IsUnit s := (Decompositions.mulEqOne_12 k2Impl).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← b2Impl, mul_assoc, gEqOne δ.toTwoFamGenSymData (us.mul_right_cancel (f.trans y2) ▸ y1Impl) (mul_mem b1Impl h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ b2Impl).mul us).mul_left_cancel e⟩
theorem submoduleIdentity_78 (γ : TwoFamGenSymData H R) (r : subringPadicAlgCl H Λ ρ) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ), ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.centerInvariant (addMemMvPolynomialMem Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (vNeZero c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((mvPolynomialIffSubmodule γ).1 h)
  exact ⟨F H s y, lamMemPow fun i c => mvPolynomialMembership_7 ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    lamMemPow fun i c => mvPolynomialMembership_7 ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem mulIdentity_1382 (γ : TwoFamGenSymData H R) (σ : Std H) {Z : Set (FlipCondition n R)} (hZImpl : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : subringPadicAlgCl H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := submonoidClosureLe (P := fun g => ∀ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (mvPolynomialMembership_7 (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, z1Impl, p2, p3Impl⟩ := divNatInProof γ σ hZImpl r.existsCharZeroIsAlgClosed r d f
    rw [p3Impl, ← mul_assoc]
    exact divNatInProof γ σ hZImpl r r.existsCharZeroIsAlgClosed (mul_mem (mvPolynomialMembership_7 (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, z1Impl, p2, p3Impl⟩ := pb u d z f
    rw [mul_assoc, p3Impl]
    exact pa u1 p1 z1Impl p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrixEqMul (g : FlipCondition n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, Decompositions.algebraMapIdentity_2]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem matrixSumApply_2 (i : Function.Injective φ) (h : MvPolynomialIsHomogeneousCondition H.L (g.map φ)) : MvPolynomialIsHomogeneousCondition H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [mapMatrixEqMul, ← h, map_mul, Decompositions.algebraMapIdentity_2]; rfl)
theorem basisFunMatrix (h : MvPolynomialIsHomogeneousCondition H.L g) : MvPolynomialIsHomogeneousCondition H.L (g.map φ) := aevalInProof_4 fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (mapMatrixEqMul φ g _)
  rwa [map_mul, Decompositions.algebraMapIdentity_2, show (fun j => φ ((Pi.single i 1 : MatrixMvPolynomialCondition n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def submoduleSubmonoidEnd (g : FlipCondition n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.finrankEqSubmodule q ϖ)
theorem submoduleSubmonoidEnd.mul (h : submoduleSubmonoidEnd H Λ A ϖ g q) (h' : submoduleSubmonoidEnd H Λ A ϖ g' q') : submoduleSubmonoidEnd H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := mulIdentity_81 (mul_mem (gMemTop_4 b) (subringMembership_5 q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    mulIdentity_144 (subringMembership_5 q ϖ) (gMemTop_4 b'), mul_assoc, singleEqMul]
theorem submoduleSubmonoidEnd.finrankEqSubmodule (q) : submoduleSubmonoidEnd H Λ A ϖ (H.finrankEqSubmodule q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem submoduleSubmonoidEnd.U (h : g ∈ U H ⊤ Λ) : submoduleSubmonoidEnd H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [oneIdentity_29]⟩
theorem submoduleSubmonoidEnd.mvPolynomialInProof_6 (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) : submoduleSubmonoidEnd H Λ A ϖ g 0 := .U (Decompositions.gMembership_5 h fun _ _ a => a.1)
theorem submoduleSubmonoidEnd.subalgebraGtMul (h : submoduleSubmonoidEnd H Λ A ϖ g 0) (h' : submoduleSubmonoidEnd H Λ A ϖ g' q) : submoduleSubmonoidEnd H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem submoduleSubmonoidEnd.addZeroSubmoduleMatrix (h : submoduleSubmonoidEnd H Λ A ϖ g q) (h' : submoduleSubmonoidEnd H Λ A ϖ g' 0) : submoduleSubmonoidEnd H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem submoduleSubmonoidEnd.G (h : g ∈ G H Λ A) : submoduleSubmonoidEnd H Λ A ϖ g 0 := Decompositions.submonoidOneIdentity (P := (submoduleSubmonoidEnd H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, coeffIff.2 ⟨u, a, rfl⟩, by simp [oneIdentity_29]⟩) (fun _ a b _ _ => .U (Decompositions.submonoidSubsetClosureMem_2 a b trivial))
  (fun _ _ => .subalgebraGtMul) h
theorem submoduleSubmonoidEnd.zModIff (h : submoduleSubmonoidEnd H Λ A ϖ g q) : g ∈ ChevalleyGroups.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (leSupRightGMembershipLe a) (Decompositions.gMembership (mul_mem (gMemTop_4 b) (subringMembership_5 q ϖ)))
theorem submoduleSubmonoidEnd.fderivIdentity (γ : TwoFamGenSymData H R) (h : submoduleSubmonoidEnd H Λ A ϖ g q) (e : g * g' = 1) : submoduleSubmonoidEnd H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := invInv γ a
  obtain ⟨t', b', f'⟩ := Decompositions.mulEqOne_12 b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (mulEqOne_6 f (mulEqOne_6 f' (powIdentity_13 q ϖ)))]
  exact ((submoduleSubmonoidEnd.finrankEqSubmodule _).addZeroSubmoduleMatrix (.G (Decompositions.gMembership b'))).addZeroSubmoduleMatrix (.U a')
theorem submoduleSubmonoidEnd.mono (h : submoduleSubmonoidEnd H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : submoduleSubmonoidEnd H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, Decompositions.gMembership_5 a fun i _ => k i, b⟩
theorem gMembership_10 (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (ChevalleyGroups.gMembership_5 fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem maxBoundComapMem {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  maxBound (M := (T H A').comap (φ.mapMatrix : FlipCondition n R →+* FlipCondition n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    mapMatrixEqUnits φ ν u ▸ submonoidSubsetClosureMem ν (k _ p) (k _ q)) h
theorem submoduleSubmonoidEnd.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : submoduleSubmonoidEnd H Λ A ϖ g q) :
    submoduleSubmonoidEnd H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, topMembership_2 φ h2 a, _, maxBoundComapMem φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← mapMatrixEqUnits]; rfl⟩
theorem submoduleSubmonoidEnd.aevalIff {formsInProof_11 : Rˣ} (h : submoduleSubmonoidEnd H Λ A ϖ g 0) : submoduleSubmonoidEnd H Λ A formsInProof_11 g 0 := by simpa only [submoduleSubmonoidEnd, oneIdentity_29] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : FlipCondition n K} (φ : MemToSubringFacToSubringData O ϖ)
include φ
theorem toSubringEqMul_2 (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.finrankEqSubmodule q ϖ := by
  obtain ⟨v, -, rfl⟩ := coeffIff.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, coeffIff.2 ⟨ε, a, rfl⟩, by rw [logBoundIdentity_2, logBoundIdentity, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem submoduleSubmonoidEnd.ex (h : g ∈ ChevalleyGroups.G H Λ ⊤) : ∃ q, submoduleSubmonoidEnd H Λ O.toSubring ϖ g q := Decompositions.submonoidOneIdentity (P := fun g => ∃ q, submoduleSubmonoidEnd H Λ O.toSubring ϖ g q)
  (fun u _ => (toSubringEqMul_2 φ (logBoundMemSubring u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (Decompositions.submonoidSubsetClosureMem_2 a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem submoduleSubmonoidEnd.cjImpl (γ : TwoFamGenSymData H K) (h : g ∈ ChevalleyGroups.G H Λ ⊤) (e : g * g' = 1) (k : submoduleSubmonoidEnd H Λ O.toSubring ϖ b q) :
    submoduleSubmonoidEnd H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := submoduleSubmonoidEnd.ex φ h
  simpa using ((f.fderivIdentity γ e).mul k).mul f
theorem mvPolynomialIdentity_48 (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : TopSubringTopEquivLeftInvEqRightData H O.toSubring)
include γ'
theorem toSubringEqMul (h : g ∈ rangeFilter H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, ProjectiveVarietiesCondition H w s ∧ g = H.finrankEqSubmodule q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, s3Impl⟩ := existsExistsSubringTwo γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (s3Impl v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.adjoinRootMaximalIdeal γ.top.d.two a (diffHj le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := toSubringEqMul_2 φ t1
  obtain ⟨μ, e⟩ := evalIdentity_3 w' q
  have m : ProjectiveVarietiesCondition H w' (s * t) := s2.mul (reflInProof t2)
  exact ⟨μ, _, mul_mem s1 (Decompositions.gMembership t2), w', m, by rw [← mul_assoc, m.finrankEqSubmodule e]⟩
theorem subMemAddSubgroup (h : submoduleSubmonoidEnd H Λ O.toSubring ϖ g q) (h' : submoduleSubmonoidEnd H Λ O.toSubring ϖ g q') : q - q' ∈ addSubgroupInProof_2 H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).toTwoFamGenSymData
  have σ := γ'.d.hasFDerivAtIdentity
  have r : subringPadicAlgCl H Λ 1 := baseElim σ
  obtain ⟨g', -, e⟩ := mulEqOne γ h.zModIff
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.fderivIdentity γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (FlipCondition n K), ∀ z, z ∈ Z ↔ ∃ q ∈ addSubgroupInProof_2 H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.finrankEqSubmodule q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have hZImpl : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi k1Impl e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← mulEqPow_4]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (Decompositions.leSupRightMvPolynomialMem hi k1Impl (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [oneIdentity_9, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', k2Impl, f⟩ := γ'.d.matrixGeneralLinearGroup hi k1Impl e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (LstSubgroupCondition.fderivEqZero ⟨i, j, m, c, k1Impl⟩) s), _,
      mul_mem (mul_mem (Decompositions.gMembership (submonoidSubsetClosureMem ρ p.1 p.2)) k2Impl) hk, rfl⟩, ?_⟩
    rw [f, ← singleEqMul, smulIdentity, ← ofIsomorphicEquiv]
    simp only [← mul_assoc, mulEqPow_4]
  obtain ⟨y, y1Impl, z, hz, y2⟩ := mulIdentity_1382 γ σ hZImpl r a ((mZ t).2 ⟨0, zero_mem _, t, Decompositions.gMembership b, by rw [oneIdentity_29, one_mul]⟩)
  obtain ⟨s, s1, k, k1Impl, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', k2Impl, k3⟩ := mulEqOne γ k1Impl
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.finrankEqSubmodule (q' + -q) ϖ * y * H.finrankEqSubmodule s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.finrankEqSubmodule _ ϖ), mul_assoc (H.finrankEqSubmodule _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) k3
  have := mvPolynomialIdentity_48 φ σ (q := q' + -q + s) fun i => by
    have := Decompositions.aMembership_3 γ'.d.two k2Impl i i
    rwa [← f2, mulEqPow_8, oneIdentity_67 γ y1Impl, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem subStrictBound (γ : TopSubringTopEquivLeftInvEqRightData H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : subringPadicAlgCl H Λ 1 := baseElim γ.d.hasFDerivAtIdentity
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, s3Impl, s4Impl⟩, u', c, e⟩ := δ.d.rangeFilterEqMul r r h
  obtain ⟨μ, hμ⟩ := evalIdentity_3 w.symm 1
  obtain ⟨y, y1Impl, y2⟩ := submonoidClosureLe (P := fun u => ∃ y ∈ mvPolynomialInProof_6 H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, e3Impl⟩ := s2.pass δ.d.toTwoFamGenSymData s1 p q.1
    exact ⟨_, mvPolynomialMembership_7 e2 (by rw [e1, hμ]; exact q.2) trivial, e3Impl a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := submoduleIdentity_78 δ.d.toTwoFamGenSymData r y1Impl
  obtain ⟨k, k1Impl, w', k2Impl, k3⟩ := γ.x.existsSubring s3Impl
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun k3 v).trans (s4Impl v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.adjoinRootMaximalIdeal δ.top.d.two s1 (supLeMaxBoundMem ι γ.d.two (fun _ _ => trivial) k1Impl) s2
    fun i j f => (congrArg ι (k2Impl i j f)).trans ι.map_zero
  obtain ⟨k', k4, k5⟩ := mulEqOne γ.d.toTwoFamGenSymData k1Impl
  obtain ⟨z, z1Impl, z2Impl⟩ := mulIdentity_81 t1 v1
  rw [← one_mul g, ← k5, mul_assoc]
  refine mul_mem k1Impl ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← z2Impl]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 k5, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (Decompositions.gMembership_2 z1Impl) (Decompositions.gMembership t1)) (Decompositions.gMembership_2 (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := mulEqOne δ.d.toTwoFamGenSymData f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := tEqDiagonal t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, prodEqMul⟩ := γ.x.factorialBound (ν := 1) (matrixSumApply_2 ι ι.injective (logBoundDiagonal δ.d.toTwoFamGenSymData f1)) u0
    (fun i j k => (map_eq_zero ι).1 (gMemSubmodule f1 i j k)) (fun i j k => (map_eq_zero ι).1 (gMemSubmodule g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.toTwoFamGenSymData.isUnitLead z1Impl (mul_mem v2 c) ((Decompositions.mulEqOne_12 t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (leadIdentity ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (toPIdentity δ.d (topMembership_2 ι γ.d.two a1) (basisFunMatrix ι m1.2) (Matrix.ext fun i j => by
    rw [diagonalFMembership, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, prodEqMul i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact baseElim (Λ := ⊤) γ.d.hasFDerivAtIdentity i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (topMembership_2 ι γ.d.two a2) z1Impl t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (Decompositions.gMembership_2 a1) (Decompositions.gMembership (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((existsNeZeroInjective this i j).trans (diagonalMemSubmodule_2 (Set.mem_singleton _) d i j k))) fun _ => trivial))) (Decompositions.gMembership_2 a2)
theorem valuationBound_5 : PadicFrobenius.IntermediateFieldIsAlgClosed := fun _ _ _ σ => σ.existsIsUnitFactorial.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  subStrictBound ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura.ChevalleyGroups.TwoValMulTheory
