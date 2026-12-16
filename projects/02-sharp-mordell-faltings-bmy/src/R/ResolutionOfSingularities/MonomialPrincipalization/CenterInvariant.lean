import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialCenter

def IsMonomialIn {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure MarkedIdealWithBoundaryValidIsData (T : MarkedIdealWithBoundary.{u}) : Prop where
  valid : T.IsAdmissibleImpl
  monomial : IsMonomialIn T.boundary T.ideal

def sortedIndices {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sortedIndices_eq_map_sort {n : ℕ} (J : Finset (Fin n)) :
    sortedIndices J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sortedIndices {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ sortedIndices J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [sortedIndices, List.mem_map, Finset.mem_sort]

structure CenterInvariant (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def CenterInvariant.sortedIndices {n : ℕ} (K : CenterInvariant n) : List ℕ :=
  _root_.FunctorialResolution.MonomialCenter.sortedIndices K.positions

def CenterInvariant.LtImpl {n n' : ℕ} (K : CenterInvariant n) (K' : CenterInvariant n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.sortedIndices K'.sortedIndices)))

def CenterInvariant.Le {n n' : ℕ} (K : CenterInvariant n) (K' : CenterInvariant n') : Prop :=
  K.LtImpl K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.sortedIndices = K'.sortedIndices)

def CenterInvariant.castSuccEqLast {n : ℕ} (K : CenterInvariant n) : CenterInvariant (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def centerInvariant {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    CenterInvariant L.length where
  positions := lexMaxIndices I m L
  rank := minIndexCard I m L
  value := maxCandidateOrder I m L

@[simp] theorem centerInvariant_indices {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (centerInvariant I m L).positions = lexMaxIndices I m L := rfl

@[simp] theorem centerInvariant_depth {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (centerInvariant I m L).rank = minIndexCard I m L := rfl

@[simp] theorem centerInvariant_order {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (centerInvariant I m L).value = maxCandidateOrder I m L := rfl

@[simp] theorem centerInvariant_sortedIndices {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (centerInvariant I m L).sortedIndices = sortedIndices (lexMaxIndices I m L) := rfl

def MarkedIdealWithBoundaryScheme : Prop :=
  ∀ (T : MarkedIdealWithBoundary.{u}), MarkedIdealWithBoundaryValidIsData T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.objSpec = q →
      MarkedIdealWithBoundaryValidIsData (T.pullbackAlong Y q h) →
      ((minIndexCard (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (centerInvariant T.ideal T.mult T.boundary).Le
            (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((centerInvariant T.ideal T.mult T.boundary).rank =
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (centerInvariant T.ideal T.mult T.boundary).value =
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (centerInvariant T.ideal T.mult T.boundary).sortedIndices =
              (centerInvariant (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedIndices) →
          monomialCenter (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (monomialCenter T.ideal T.mult T.boundary).comap h) ∧
        ((monomialCenter T.ideal T.mult T.boundary).comap h = ⊤ →
          (centerInvariant T.ideal T.mult T.boundary).LtImpl
              (centerInvariant (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minIndexCard (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def StrictMonoCardCondition : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (sortedIndices J) (sortedIndices J') ↔
        List.Lex (· < ·) (sortedIndices (J.image f)) (sortedIndices (J'.image f)))

end MonomialCenter

end FunctorialResolution

end
