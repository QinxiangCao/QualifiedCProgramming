/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1003.p1003_lib */
/*@ Extern
 (CoordinateList : list Z -> Prop)
 (RectangleCovers : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (CarpetCovers : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (UncoveredSuffix : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
 (TopCarpet : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
int rectangle_covers(int left, int bottom, int width, int height, int x, int y)
/*@ Require 0<=left && left<=100000 && 0<=bottom && bottom<=100000 &&
            0<=width && width<=100000 && 0<=height && height<=100000
    Ensure (__return==1 && RectangleCovers(left,bottom,width,height,x,y)) ||
           (__return==0 && !RectangleCovers(left,bottom,width,height,x,y))
*/
{
 if(x<left)return 0;
 if(x>left+width)return 0;
 if(y<bottom)return 0;
 if(y>bottom+height)return 0;
 return 1;
}
int top_carpet(int count, int *left, int *bottom, int *width, int *height, int x, int y)
/*@ With (left_values bottom_values width_values height_values : list Z)
 Require 0<=count && count<=10000 &&
         Zlength(left_values)==count && Zlength(bottom_values)==count &&
         Zlength(width_values)==count && Zlength(height_values)==count &&
         CoordinateList(left_values) && CoordinateList(bottom_values) &&
         CoordinateList(width_values) && CoordinateList(height_values) &&
         IntArray::full(left,count,left_values) * IntArray::full(bottom,count,bottom_values) *
         IntArray::full(width,count,width_values) * IntArray::full(height,count,height_values)
 Ensure TopCarpet(left_values,bottom_values,width_values,height_values,x,y,__return) &&
         IntArray::full(left,count,left_values) * IntArray::full(bottom,count,bottom_values) *
         IntArray::full(width,count,width_values) * IntArray::full(height,count,height_values)
*/
{
 int index=count;
 /*@ Inv Assert
     count==count@pre && left==left@pre && bottom==bottom@pre &&
     width==width@pre && height==height@pre && x==x@pre && y==y@pre &&
     0<=count && count<=10000 && 0<=index && index<=count &&
     Zlength(left_values)==count && Zlength(bottom_values)==count &&
     Zlength(width_values)==count && Zlength(height_values)==count &&
     CoordinateList(left_values) && CoordinateList(bottom_values) &&
     CoordinateList(width_values) && CoordinateList(height_values) &&
     UncoveredSuffix(left_values,bottom_values,width_values,height_values,index,x,y) &&
     IntArray::full(left,count,left_values) *
     IntArray::full(bottom,count,bottom_values) *
     IntArray::full(width,count,width_values) *
     IntArray::full(height,count,height_values)
 */
 while(index>0){
  index=index-1;
  int covered=rectangle_covers(left[index],bottom[index],width[index],height[index],x,y);
  if(covered==1)return index+1;
 }
 return -1;
}
