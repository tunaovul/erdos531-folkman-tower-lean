import Erdos531FolkmanTower

/-! Checks that `Erdos531FolkmanTower.proof` proves `Erdos531FolkmanTower.statement` and prints
the axioms the proof depends on. -/

theorem check : Erdos531FolkmanTower.statement := Erdos531FolkmanTower.proof

#print axioms check
