module
public import DistinctCycleLengths.V2C8CatalogueCover
import DistinctCycleLengths.V2C8CatalogueGroup000
import DistinctCycleLengths.V2C8CatalogueGroup001
import DistinctCycleLengths.V2C8CatalogueGroup002
import DistinctCycleLengths.V2C8CatalogueGroup003
import DistinctCycleLengths.V2C8CatalogueGroup004
import DistinctCycleLengths.V2C8CatalogueGroup005
import DistinctCycleLengths.V2C8CatalogueGroup006
import DistinctCycleLengths.V2C8CatalogueGroup007
import DistinctCycleLengths.V2C8CatalogueGroup008
import DistinctCycleLengths.V2C8CatalogueGroup009
import DistinctCycleLengths.V2C8CatalogueGroup010
import DistinctCycleLengths.V2C8CatalogueGroup011
import DistinctCycleLengths.V2C8CatalogueGroup012
import DistinctCycleLengths.V2C8CatalogueGroup013
import DistinctCycleLengths.V2C8CatalogueGroup014
import DistinctCycleLengths.V2C8CatalogueGroup015

namespace DistinctCycleLengths.V2C8Raw
public theorem sector00 : Sector 0 := by
  intro i
  fin_cases i
  · exact group000
  · exact group001
  · exact group002
  · exact group003
  · exact group004
  · exact group005
  · exact group006
  · exact group007
  · exact group008
  · exact group009
  · exact group010
  · exact group011
  · exact group012
  · exact group013
  · exact group014
  · exact group015

end DistinctCycleLengths.V2C8Raw
