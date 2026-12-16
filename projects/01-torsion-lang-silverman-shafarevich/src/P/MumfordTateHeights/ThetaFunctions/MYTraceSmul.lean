import P.MumfordTateHeights.SymplecticBlockEmbeddings.MatrixIdentity

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev polynomialIdentity (N : ℕ) : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrixIff {N : ℕ} {A B : matrixSymplecticGroup g ℤ} : CoreCondition N A B ↔ polynomialIdentity N A = polynomialIdentity N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem existsAlgebraMapRange {D : ℤ} {Z : matrixSymplecticGroup g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem polynomialIdentityEqZero {N : ℕ} {A : matrixSymplecticGroup g ℤ} : polynomialIdentity N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => existsAlgebraMapRange fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def weierstrassPIdentity (𝔩 : Lie g) : Submodule ℤ (matrixSymplecticGroup g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem inrBound {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : matrixSymplecticGroup g ℤ} (h : derivationInProof (c • A) ∈ 𝔩) : derivationInProof A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (mapApplyMatrixEq c A ▸ h)

theorem finrankIdentity_100 (𝔩 : Lie g) : Module.finrank ℤ (weierstrassPIdentity 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (weierstrassPIdentity 𝔩)
  let f : weierstrassPIdentity 𝔩 →ₗ[ℤ] matrixSymplecticGroup g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (weierstrassPIdentity 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (injectiveInProof_6 h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := evalIff A
      have hB : derivationInProof B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (matrixSymplecticGroup g (ZMod N)) :=
  ((polynomialIdentity N).toAddMonoidHom.comp (weierstrassPIdentity 𝔩).subtype.toAddMonoidHom).range

theorem cardEqFinrank_13 {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← finrankIdentity_100, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => polynomialIdentityEqZero.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, inrBound (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem pNeNatDegree_2 {u u' : ℕ → matrixSymplecticGroup g ℤ} {𝔩 lieInProof_138 : Lie g} (h : ∀ N, 0 < N → CoreCondition N (u' N * u N) 1)
    (hc : SupportMonomialCondition u (mulEqDiagonal 𝔩) (mulEqDiagonal lieInProof_138)) (hr : Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩) :
    SupportMonomialCondition u' (mulEqDiagonal lieInProof_138) (mulEqDiagonal 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := matrixIff.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨polynomialIdentity N (u N) * x * polynomialIdentity N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show polynomialIdentity N B = polynomialIdentity N (u N) * polynomialIdentity N A * polynomialIdentity N (u' N) from ?_⟩
      rw [← map_mul, matrixIff.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N lieInProof_138))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => polynomialIdentity N (u' N) * z.1 * polynomialIdentity N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (polynomialIdentity N (u' N)) (polynomialIdentity N (u N)), mul_one] using this),
      by rw [cardEqFinrank_13 hN, cardEqFinrank_13 hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, matrixIff.2 ?_⟩
  rw [map_mul, map_mul, ← show polynomialIdentity N (u N) * polynomialIdentity N A * polynomialIdentity N (u' N) = polynomialIdentity N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem traceIdentity_4 {N : ℕ} {A B Y : matrixSymplecticGroup g ℤ} (h : (((N : ℚ) • derivationInProof A - derivationInProof B) * derivationInProof Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← mulIdentity_12, ← mulIdentity_12, derivationEqTrace, derivationEqTrace,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem traceDivisibility {N : ℕ} {a a' x x' y y' : matrixSymplecticGroup g ℤ} (h : CoreCondition N (a' * a) 1) (hx : CoreCondition N (a * x) (x' * a))
    (hy : CoreCondition N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [matrixIff, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (polynomialIdentity N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (polynomialIdentity N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem k1Impl : submoduleMatrix_9 := fun g u u' 𝔩 lieInProof_138 h hc hr => by
  refine ⟨pNeNatDegree_2 h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, derivationInProof_6⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨B2Impl, prodEqMul, powBoundInProof⟩ := derivationInProof_6 A'
  obtain ⟨constantZeroImpl, m0, starIdentitySubEqAddNeg⟩ := dX (u' D * A' * u D)
  obtain ⟨B1Impl, m1, c1⟩ := hc D hD constantZeroImpl m0
  have D0Impl : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have maxLeMaxRightMap : (X : ℤ) • B2Impl ∈ weierstrassPIdentity lieInProof_138 := Submodule.smul_mem _ _ prodEqMul
  have mZ := sub_mem maxLeMaxRightMap (Submodule.smul_mem (weierstrassPIdentity lieInProof_138) (D : ℤ) (x := B1Impl) m1)
  obtain ⟨W, hW⟩ := existsAlgebraMapRange (D := D) (Z := (X : ℤ) • B2Impl - (D : ℤ) • B1Impl) fun i j => by
    obtain ⟨Y', mY', hUpdateBoundIdentity⟩ := derivationInProof_6 (single j i 1)
    obtain ⟨Y, divisorsImageInr, ratFunc_6⟩ := pNeNatDegree_2 h hc hr D hD Y' mY'
    have e1 := traceIdentity_4 (hUpdateBoundIdentity _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← traceIdentity_4 (powBoundInProof _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' D0Impl] at e1
    have e2 := traceDivisibility (x := u' D * A' * u D) (x' := A') (h D hD) (matrixIff.2 (by
      have h1 := matrixIff.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) ratFunc_6
    convert dvd_sub (e2.mul_left X) (traceDivisibility (h D hD) c1 ratFunc_6) using 1
    rw [e1, ← traceIdentity_4 (starIdentitySubEqAddNeg _ divisorsImageInr)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨B1Impl + W, inrBound D0Impl (hW ▸ maxLeMaxRightMap), fun Y hY => ?_⟩
  replace hW := congrArg derivationInProof hW
  rw [mapApplyMatrixEq, mapApplyMatrixEq, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, powBoundInProof Y hY, smul_zero]

end SiegelModularVarieties.MumfordTateBounds.T
