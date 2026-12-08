module
public import DistinctCycleLengths.V2C8CatalogueCover
import DistinctCycleLengths.V2C8CatalogueGroup256
import DistinctCycleLengths.V2C8CatalogueGroup257
import DistinctCycleLengths.V2C8CatalogueGroup258
import DistinctCycleLengths.V2C8CatalogueGroup259
import DistinctCycleLengths.V2C8CatalogueGroup260
import DistinctCycleLengths.V2C8CatalogueGroup261
import DistinctCycleLengths.V2C8CatalogueGroup262
import DistinctCycleLengths.V2C8CatalogueGroup263
import DistinctCycleLengths.V2C8CatalogueGroup264
import DistinctCycleLengths.V2C8CatalogueGroup265
import DistinctCycleLengths.V2C8CatalogueGroup266
import DistinctCycleLengths.V2C8CatalogueGroup267
import DistinctCycleLengths.V2C8CatalogueGroup268
import DistinctCycleLengths.V2C8CatalogueGroup269
import DistinctCycleLengths.V2C8CatalogueGroup270
import DistinctCycleLengths.V2C8CatalogueGroup271

namespace DistinctCycleLengths.V2C8Raw
public theorem sector16 : Sector 16 := by
  intro i
  fin_cases i
  · exact group256
  · exact group257
  · exact group258
  · exact group259
  · exact group260
  · exact group261
  · exact group262
  · exact group263
  · exact group264
  · exact group265
  · exact group266
  · exact group267
  · exact group268
  · exact group269
  · exact group270
  · exact group271

end DistinctCycleLengths.V2C8Raw
