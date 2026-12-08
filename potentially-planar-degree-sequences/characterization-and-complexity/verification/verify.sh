#!/bin/sh
set -eu
verification=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$verification/../lean"

lake build
lake build sparse-boundary/SparseBoundary wagnerBridge/WagnerBridge
lake env lean Audit.lean
lake env lean packages/recognition/Audit.lean
lake env lean packages/planarity/Audit.lean
lake env lean "$verification/Audit.lean"
lake env lean "$verification/AuditEG.lean"

lake env leanchecker -v AtlasEG BoundaryEG SparseInterior FullBoundary BoundaryCorollaries
lake env leanchecker -v HardnessResult StellationResult EliminationResult PrescriptionCost UnaryHardness \
  TargetLanguagesResult TargetLanguagesWire TargetStackedBridge WireOutput \
  ListingResult CatalogueResult CompactBoundaryPrefix RowRecognition IntervalCosts \
  IntervalExamples FixedTypeLanguage StackedTableResult StackedCensus MidpointResult \
  WorkedMidpoint TraceDeterminant KirchhoffInput DiamondDeterminant EncodingExamples \
  FiniteRowChecksAtlas QuadraticTransfer CompactBoundaryMarks RawVerifierResult RawVerifierOrbit
lake env leanchecker -v PlanarDegreeSequences
python3 "$verification/replay.py" "$@"
